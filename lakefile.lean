import Lake

open Lake DSL

package CollatzEndpointTransportPalomar where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.1"

@[default_target]
lean_lib CollatzEndpointTransport where
  moreLeanArgs := #["-DmaxHeartbeats=20000000"]
  globs := #[
    .submodules `CollatzEndpointTransport.Common,
    .submodules `CollatzEndpointTransport.Linear
  ]

lean_lib Challenge where
  globs := #[.one `Challenge]

lean_lib Solution where
  moreLeanArgs := #["-DmaxHeartbeats=20000000"]
  globs := #[.one `Solution]

lean_lib Audit where
  moreLeanArgs := #["-DmaxHeartbeats=20000000"]
  globs := #[.one `Audit]
