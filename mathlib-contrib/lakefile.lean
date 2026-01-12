import Lake
open Lake DSL

package MathlibContrib where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.26.0"

@[default_target]
lean_lib Mathlib where
  roots := #[
    `Mathlib.NumberTheory.UnitaryDivisor,
    `Mathlib.NumberTheory.UnitaryPerfect,
    `Mathlib.NumberTheory.UnitaryPerfect.StructuralConstraints,
    `Mathlib.NumberTheory.BiunitaryDivisor,
    `Mathlib.NumberTheory.BiunitaryPerfect
  ]
