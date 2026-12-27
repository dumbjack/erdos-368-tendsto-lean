/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 368 — Pólya's Theorem

Target statement adapted verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/368.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
-/

@[expose] public section

namespace Erdos368

open Filter

/-- The largest prime factor of $n(n+1)$. -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

/-- Pólya [Po18] proved that $F(n)\to\infty$ as $n\to\infty$. -/
theorem erdos_368.variants.tendsto : Tendsto F atTop atTop := by
  sorry

end Erdos368
