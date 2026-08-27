#!/usr/bin/env ruby
# frozen_string_literal: true

require "yaml"

path = ARGV.fetch(0, "formalization.yaml")
text = File.binread(path).force_encoding(Encoding::UTF_8)
abort "#{path} is not valid UTF-8" unless text.valid_encoding?

document = YAML.safe_load(text, permitted_classes: [], permitted_symbols: [], aliases: false)
abort "#{path} must contain one top-level mapping" unless document.is_a?(Hash)
abort "#{path}: version must be v0.4" unless document["version"] == "v0.4"

required_mappings = %w[project classification automation review]
missing = required_mappings.reject { |key| document[key].is_a?(Hash) }
abort "#{path}: missing mappings: #{missing.join(', ')}" unless missing.empty?

project = document["project"]
abort "#{path}: project.license must be Apache-2.0" unless project["license"] == "Apache-2.0"
abort "#{path}: project.description is required" unless
  project["description"].is_a?(String) && !project["description"].strip.empty?
abort "#{path}: sources must be nonempty" unless
  document["sources"].is_a?(Array) && !document["sources"].empty?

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

puts "#{path} contains no TEMPLATE values and passes local structural checks"
