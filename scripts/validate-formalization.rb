#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "find"
require "open3"
require "yaml"

path = ARGV.fetch(0, "formalization.yaml")
provenance_path = ARGV.fetch(1, "SOURCE_PROVENANCE.md")
comparator_path = ARGV.fetch(2, "comparator.json")
license_path = ARGV.fetch(3, "LICENSE")
manifest_path = ARGV.fetch(4, "lake-manifest.json")
text = File.binread(path).force_encoding(Encoding::UTF_8)
abort "#{path} is not valid UTF-8" unless text.valid_encoding?
abort "#{path} exceeds Palomar's 256 KiB limit" if text.bytesize > 256 * 1024

reject_ambiguous_yaml = lambda do |node, location|
  case node
  when Psych::Nodes::Stream, Psych::Nodes::Document, Psych::Nodes::Sequence
    node.children.each_with_index do |child, index|
      reject_ambiguous_yaml.call(child, "#{location}[#{index}]")
    end
  when Psych::Nodes::Mapping
    keys = {}
    node.children.each_slice(2) do |key_node, value_node|
      abort "#{path}: mapping keys must be scalar at #{location}" unless
        key_node.is_a?(Psych::Nodes::Scalar)
      key = key_node.value
      abort "#{path}: YAML merge keys are not allowed at #{location}" if key == "<<"
      abort "#{path}: duplicate YAML key #{key.inspect} at #{location}" if keys.key?(key)
      keys[key] = true
      reject_ambiguous_yaml.call(value_node, "#{location}.#{key}")
    end
  end
end
reject_ambiguous_yaml.call(Psych.parse_stream(text), "$")

document = YAML.safe_load(text, permitted_classes: [], permitted_symbols: [], aliases: false)
abort "#{path} must contain one top-level mapping" unless document.is_a?(Hash)
abort "#{path}: version must be v0.4" unless document["version"] == "v0.4"

required_mappings = %w[project repository classification automation status fidelity review alignment]
missing = required_mappings.reject { |key| document[key].is_a?(Hash) }
abort "#{path}: missing mappings: #{missing.join(', ')}" unless missing.empty?

project = document["project"]
abort "#{path}: project.name is required and must not exceed 300 characters" unless
  project["name"].is_a?(String) && project["name"].strip.length.between?(1, 300)
abort "#{path}: project.license must be Apache-2.0" unless project["license"] == "Apache-2.0"
abort "#{path}: project.description is required and must not exceed 10,000 characters" unless
  project["description"].is_a?(String) && project["description"].strip.length.between?(1, 10_000)
abort "#{path}: sources must be nonempty" unless
  document["sources"].is_a?(Array) && !document["sources"].empty?

orcid_pattern = /\A\d{4}-\d{4}-\d{4}-\d{3}[\dX]\z/
valid_orcid_checksum = lambda do |orcid|
  compact = orcid.delete("-")
  total = compact[0, 15].each_char.reduce(0) { |sum, digit| (sum + digit.to_i) * 2 }
  remainder = (12 - (total % 11)) % 11
  compact[-1] == (remainder == 10 ? "X" : remainder.to_s)
end
%w[authors responsible_maintainers].each do |field|
  people = project[field]
  abort "#{path}: project.#{field} must be a nonempty list" unless
    people.is_a?(Array) && !people.empty?

  people.each_with_index do |person, index|
    location = "project.#{field}[#{index}]"
    abort "#{path}: #{location} must be a person mapping" unless person.is_a?(Hash)

    name = person["name"]
    abort "#{path}: #{location}.name is required" unless
      name.is_a?(String) && !name.strip.empty?
    abort "#{path}: #{location}.name must not contain an ORCID iD" if
      name.match?(/ORCID|\d{4}-\d{4}-\d{4}-\d{3}[\dX]/i)

    orcid = person["orcid"]
    abort "#{path}: #{location}.orcid must be a bare ORCID iD" unless
      orcid.is_a?(String) && orcid.match?(orcid_pattern) && valid_orcid_checksum.call(orcid)
  end
end
abort "#{path}: project authors and responsible maintainers must agree for this project" unless
  project["authors"] == project["responsible_maintainers"]

repository = document["repository"]
abort "#{path}: repository.role must be substantive-development" unless
  repository["role"] == "substantive-development"
abort "#{path}: substantive-development must not declare repository.substantive_formalization" if
  repository.key?("substantive_formalization")

arxiv = document.dig("classification", "arxiv")
expected_arxiv = %w[math.NT math.PR]
abort "#{path}: classification.arxiv must be exactly #{expected_arxiv.inspect}" unless
  arxiv.is_a?(Array) && arxiv.sort == expected_arxiv.sort && arxiv.uniq.length == arxiv.length

msc2020 = document.dig("classification", "msc2020")
expected_msc2020 = %w[11B83 37P99 60F10]
abort "#{path}: classification.msc2020 must be exactly #{expected_msc2020.inspect}" unless
  msc2020.is_a?(Array) && msc2020.sort == expected_msc2020.sort &&
    msc2020.uniq.length == msc2020.length

source_relationships = %w[formalizes adapts independently-proves background other]
source_endorsements = %w[participated endorsed no-response not-contacted declined n/a other]
source_types = ["paper", "book", "web discussion", "folklore", "original-proof", "other"]
document["sources"].each_with_index do |source, index|
  location = "sources[#{index}]"
  abort "#{path}: #{location} must be a mapping" unless source.is_a?(Hash)
  abort "#{path}: #{location}.title is required" unless
    source["title"].is_a?(String) && !source["title"].strip.empty?
  abort "#{path}: #{location}.relationship is invalid" unless
    source_relationships.include?(source["relationship"])
  abort "#{path}: #{location}.type is invalid" if
    source.key?("type") && !source_types.include?(source["type"])
  authors = source.fetch("authors", [])
  abort "#{path}: #{location}.authors must be a list of nonempty names" unless
    authors.is_a?(Array) && authors.all? { |name| name.is_a?(String) && !name.strip.empty? }
  endorsement = source["author_endorsement"]
  abort "#{path}: #{location}.author_endorsement is invalid" if
    endorsement && !source_endorsements.include?(endorsement)
  identifier = source["id"]
  if identifier.is_a?(String) && identifier.start_with?("doi:")
    abort "#{path}: #{location}.id is not a valid DOI identifier" unless
      identifier.match?(%r{\Adoi:10\.\d{4,9}/\S+\z}i)
  end
  abort "#{path}: #{location}.location must identify the result within the source" unless
    source["location"].is_a?(String) && !source["location"].strip.empty? &&
      !source["location"].start_with?("http://", "https://")
end
abort "#{path}: a source-based result must include a substantive source relationship" unless
  document["sources"].any? do |source|
    %w[formalizes adapts independently-proves].include?(source["relationship"])
  end

related_relationships = %w[builds-on adapts independent supersedes other]
related = document.fetch("related_formalizations", [])
abort "#{path}: related_formalizations must be a list" unless related.is_a?(Array)
related.each_with_index do |item, index|
  location = "related_formalizations[#{index}]"
  abort "#{path}: #{location} must be a mapping" unless item.is_a?(Hash)
  abort "#{path}: #{location}.id is required" unless
    item["id"].is_a?(String) && !item["id"].strip.empty?
  abort "#{path}: #{location}.relationship is invalid" unless
    related_relationships.include?(item["relationship"])
  identifier = item["id"]
  abort "#{path}: #{location}.id must be a DOI identifier or an HTTPS URL" unless
    identifier.match?(%r{\Adoi:10\.\d{4,9}/\S+\z}i) || identifier.start_with?("https://")
end

methods = document.dig("automation", "methods")
abort "#{path}: automation.methods must be a nonempty list" unless
  methods.is_a?(Array) && !methods.empty?
methods.each_with_index do |method, index|
  abort "#{path}: automation.methods[#{index}].method is invalid" unless
    method.is_a?(Hash) && %w[manual copilot agent autonomous other].include?(method["method"])
  next unless %w[copilot agent autonomous].include?(method["method"])

  abort "#{path}: automation.methods[#{index}].models must identify the assisted models" unless
    method["models"].is_a?(Array) &&
      method["models"].all? { |model| model.is_a?(String) && !model.strip.empty? } &&
      !method["models"].empty?
end

review_status = document.dig("review", "status")
abort "#{path}: review.status must remain self-assessed until independent review is recorded" unless
  review_status == "self-assessed"
abort "#{path}: review.reviewers must remain empty while review.status is self-assessed" unless
  document.dig("review", "reviewers") == []

scope = document.dig("status", "scope")
abort "#{path}: status.scope is required" unless scope.is_a?(String) && !scope.strip.empty?

submission_authority =
  /immutable\s+commit\s+named\s+by\s+a\s+Palomar\s+submission\s+is\s+the\s+authoritative\s+substantive\s+formalization\s+snapshot/i
abort "#{path}: status.scope must make the submitted immutable commit authoritative" unless
  scope.match?(submission_authority)

scope_sentences = scope.gsub(/\s+/, " ").split(/[.!?]/)
fixed_authority = scope_sentences.find do |sentence|
  sentence.match?(/authoritative/i) && sentence.match?(/\b[0-9a-f]{40}\b/i)
end
abort "#{path}: a fixed historical SHA must not be labelled authoritative: #{fixed_authority.strip}" if
  fixed_authority

provenance_text = File.binread(provenance_path).force_encoding(Encoding::UTF_8)
abort "#{provenance_path} is not valid UTF-8" unless provenance_text.valid_encoding?

provenance_rows = provenance_text.lines.each_with_object([]) do |line, rows|
  match = line.match(/^\|\s*([^|]+?)\s*\|\s*`([^`]+)`\s*\|\s*`([0-9a-f]{40})`\s*\|$/i)
  next unless match

  rows << { role: match[1].strip, repository: match[2], commit: match[3].downcase }
end
expected_provenance_roles = [
  "Historical source revision for the refined theorem",
  "Registered Palomar version-2 baseline",
  "Earlier CET extraction source",
  "Mathlib dependency pin"
]
abort "#{provenance_path}: provenance commit roles are missing, duplicated, or unexpected" unless
  provenance_rows.map { |row| row[:role] }.sort == expected_provenance_roles.sort
abort "#{provenance_path}: one commit is assigned more than one provenance role" unless
  provenance_rows.map { |row| row[:commit] }.uniq.length == provenance_rows.length

authoritative_table_row = provenance_text.lines.find do |line|
  line.match?(/^\|[^|]*authoritative[^|]*\|[^|]*\|\s*`?[0-9a-f]{40}`?\s*\|/i)
end
abort "#{provenance_path}: historical SHAs must not appear in an authoritative table role" if
  authoritative_table_row

manifest = JSON.parse(File.binread(manifest_path))
mathlib_package = manifest.fetch("packages").find { |package| package["name"] == "mathlib" }
abort "#{manifest_path}: mathlib package pin is missing" unless mathlib_package
mathlib_revision = mathlib_package["rev"] || mathlib_package["revision"]
mathlib_provenance = provenance_rows.find { |row| row[:role] == "Mathlib dependency pin" }
abort "#{provenance_path}: Mathlib dependency role does not match #{manifest_path}" unless
  mathlib_revision.is_a?(String) && mathlib_provenance &&
    mathlib_provenance[:repository] == "leanprover-community/mathlib4" &&
    mathlib_provenance[:commit] == mathlib_revision.downcase

comparator = JSON.parse(File.binread(comparator_path))
expected_theorem =
  "CollatzEndpointTransportPalomar.quantitative_arbitrary_target_endpoint_transport"
abort "#{comparator_path}: exactly the refined endpoint-transport theorem must be selected" unless
  comparator["theorem_names"] == [expected_theorem]
abort "#{comparator_path}: unexpected Challenge/Solution modules" unless
  comparator["challenge_module"] == "Challenge" && comparator["solution_module"] == "Solution"
abort "#{comparator_path}: definition_names must be empty" unless comparator["definition_names"] == []
abort "#{comparator_path}: NanoDa must remain enabled" unless comparator["enable_nanoda"] == true

expected_axioms = %w[propext Classical.choice Quot.sound]
abort "#{comparator_path}: permitted axioms changed" unless
  comparator["permitted_axioms"].is_a?(Array) &&
    comparator["permitted_axioms"].sort == expected_axioms.sort
abort "#{path}: status axioms disagree with Comparator" unless
  document.dig("status", "axioms").is_a?(Array) &&
    document.dig("status", "axioms").sort == expected_axioms.sort
abort "#{path}: status must report zero unresolved proof obligations" unless
  document.dig("status", "sorry_count") == 0 &&
    document.dig("status", "sorry_in_definitions") == 0

main_results = document.dig("status", "main_results")
abort "#{path}: status.main_results must contain exactly the selected theorem" unless
  main_results.is_a?(Array) && main_results.length == 1
main_result = main_results.first
abort "#{path}: status.main_results disagrees with Comparator" unless
  main_result.is_a?(Hash) && main_result["declaration"] == expected_theorem &&
    main_result["file"] == "Solution.lean" &&
    main_result["comparator_config"] == comparator_path &&
    main_result["sorry_count"] == 0 &&
    main_result["axioms"].is_a?(Array) && main_result["axioms"].sort == expected_axioms.sort
abort "#{path}: selected result must explicitly report its literature dependencies" unless
  main_result["literature_dependencies"].is_a?(Array)

alignment_statements = document.dig("alignment", "statements")
abort "#{path}: alignment namespace must match the selected theorem" unless
  document.dig("alignment", "namespace") == "CollatzEndpointTransportPalomar"
abort "#{path}: alignment must contain exactly the selected theorem" unless
  alignment_statements.is_a?(Array) && alignment_statements.length == 1 &&
    alignment_statements.first.is_a?(Hash) &&
    alignment_statements.first["lean"] == expected_theorem &&
    alignment_statements.first["module"] == "Solution" &&
    alignment_statements.first["status"] == "proved" &&
    alignment_statements.first["source"].is_a?(String) &&
    !alignment_statements.first["source"].strip.empty?

expected_commit = ENV.fetch("PALOMAR_SUBMISSION_COMMIT", "").strip
unless expected_commit.empty?
  abort "PALOMAR_SUBMISSION_COMMIT must be a full 40-character SHA" unless
    expected_commit.match?(/\A[0-9a-f]{40}\z/i)

  head_commit, status = Open3.capture2("git", "rev-parse", "HEAD")
  abort "cannot resolve the checked-out Git HEAD" unless status.success?
  abort "submission commit #{expected_commit} does not match HEAD #{head_commit.strip}" unless
    expected_commit.casecmp?(head_commit.strip)
  historical_submission_row = provenance_rows.find do |row|
    row[:commit].casecmp?(expected_commit) && row[:role].match?(/historical|baseline/i)
  end
  abort "#{provenance_path}: submitted commit is mislabeled as #{historical_submission_row[:role]}" if
    historical_submission_row
end

license_text = File.binread(license_path).force_encoding(Encoding::UTF_8)
abort "#{license_path} is not valid UTF-8" unless license_text.valid_encoding?
abort "#{license_path} must be a nonempty regular file no larger than 1 MiB" unless
  File.file?(license_path) && !File.symlink?(license_path) &&
    license_text.bytesize.between?(1, 1024 * 1024)
abort "#{license_path} does not contain the Apache License 2.0 text" unless
  license_text.match?(/Apache License\s+Version 2\.0/i)

license_names = %w[LICENSE LICENCE COPYING UNLICENSE OFL]
root_licenses = Dir.children(".").select do |entry|
  basename = entry.sub(/\.(md|markdown|txt)\z/i, "")
  license_names.include?(basename.upcase)
end
abort "repository root must contain exactly one conventional licence file" unless
  root_licenses == [File.basename(license_path)]

repository_bytes = 0
symlinks = []
Find.find(".") do |entry|
  if ["./.git", "./.lake"].include?(entry)
    Find.prune
    next
  end
  stat = File.lstat(entry)
  if stat.symlink?
    symlinks << entry
  elsif stat.file?
    repository_bytes += stat.size
  end
end
abort "repository contains symbolic links: #{symlinks.join(', ')}" unless symlinks.empty?
abort "repository exceeds Palomar's 500 MiB checkout limit" if repository_bytes > 500 * 1024 * 1024

index_entries, index_status = Open3.capture2("git", "ls-files", "--stage")
abort "cannot inspect the Git index" unless index_status.success?
gitlinks = index_entries.lines.select { |line| line.start_with?("160000 ") }
abort "repository contains Git submodules: #{gitlinks.join.strip}" unless gitlinks.empty?

lfs_files, lfs_status = Open3.capture2(
  "git", "grep", "-l", "^version https://git-lfs.github.com/spec/v1$", "--"
)
abort "cannot inspect Git LFS pointers" unless [0, 1].include?(lfs_status.exitstatus)
abort "repository contains Git LFS pointers: #{lfs_files.lines.map(&:strip).join(', ')}" if
  lfs_status.success? && !lfs_files.strip.empty?

placeholders = []
walk = lambda do |value, location|
  case value
  when Hash
    value.each { |key, child| walk.call(child, "#{location}.#{key}") }
  when Array
    value.each_with_index { |child, index| walk.call(child, "#{location}[#{index}]") }
  when String
    placeholders << location if value.lstrip.match?(/\ATEMPLATE(?::|\z)/)
  end
end
walk.call(document, "$")
abort "#{path}: TEMPLATE values remain at #{placeholders.join(', ')}" unless placeholders.empty?

commit_note = expected_commit.empty? ? "" : " for submission commit #{expected_commit}"
puts "#{path} contains no TEMPLATE values and passes local structural and authority checks#{commit_note}"
