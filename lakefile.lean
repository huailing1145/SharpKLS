import Lake
open Lake DSL

package «SharpKLS» where
  leanOptions := #[
    ⟨`maxHeartbeats, 800000⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

@[default_target]
lean_lib «SharpKLS» where
  roots := #[
    `SharpKLS.Base,
    `SharpKLS.Elementary,
    `SharpKLS.Spectral,
    `SharpKLS.General
  ]
