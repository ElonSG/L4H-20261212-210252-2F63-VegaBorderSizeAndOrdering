import Target

open scoped BigOperators

private theorem ncard_eq_indicator_sum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {u | p u}.ncard = ∑ u, (if p u then (1 : ℕ) else 0) := by
  classical
  have hset : (↑(Finset.univ.filter p) : Set (Fin n)) = {u | p u} := by
    ext u
    simp
  calc
    _ = (↑(Finset.univ.filter p) : Set (Fin n)).ncard := congrArg Set.ncard hset.symm
    _ = (Finset.univ.filter p).card := Set.ncard_coe_finset _
    _ = _ := (Finset.sum_boole p Finset.univ).symm

private def cycle {i : ℕ} (side : Bool) (c : VegaColor) : VegaVertex i :=
  if side then .cycleX c else .cycleY c

private def apex {i : ℕ} (side : Bool) : VegaVertex i :=
  if side then .apexY else .apexX

private noncomputable def side_size {n i : ℕ} (f : Fin n → VegaVertex i) (side : Bool) : ℕ :=
  VegaClassSize f (apex side) + VegaClassSize f (cycle side .red) +
    VegaClassSize f (cycle side .blue) + VegaClassSize f (cycle side .green)

private theorem size_partition {n i : ℕ} (f : Fin n → VegaVertex i) :
    VegaBorderSize f .red + VegaBorderSize f .blue + VegaBorderSize f .green +
      side_size f true + side_size f false = n := by
  classical
  unfold side_size VegaClassSize VegaBorderSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _u : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u _
      cases hf : f u <;> simp [VegaBorderColor, apex, cycle]
      all_goals (rename_i c; cases c <;> simp)
    _ = n := by simp

private theorem apex_degree {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (ha : ∀ u, VegaAllowed dY dR (f u)) (side : Bool)
    (h : VegaAllowed dY dR (apex side : VegaVertex i)) :
    VegaDegree dY dR f (apex side) = side_size f (!side) := by
  classical
  unfold VegaDegree side_size VegaClassSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hu := ha u
  clear ha
  cases side <;> cases hf : f u <;>
    simp_all [VegaAdj, VegaAllowed, VegaForward, apex, cycle]
  all_goals (rename_i c; cases c <;> simp_all)

private theorem degree_and_class {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (ha : ∀ u, VegaAllowed dY dR (f u)) (side : Bool) (c : VegaColor) :
    VegaDegree dY dR f (cycle (!side) c) + VegaClassSize f (cycle side c) =
      VegaBorderSize f c + side_size f side := by
  classical
  unfold VegaDegree side_size VegaClassSize VegaBorderSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hu := ha u
  clear ha
  cases side <;> cases c <;> cases hf : f u <;>
    simp_all [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, apex, cycle]
  all_goals (rename_i col; cases col <;> simp_all)

private theorem min_degree {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (h : VegaBlowup G dY dR f) (hm : OneThirdMinimumDegree G)
    (v : VegaVertex i) (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 ≤ VegaDegree dY dR f v := by
  obtain ⟨a, ha⟩ := h.2.1 v hv
  have hset : G.neighborSet a = {b | VegaAdj dY dR v (f b)} := by
    ext b
    change G.Adj a b ↔ VegaAdj dY dR v (f b)
    rw [h.2.2 a b, ha]
  have ha := hm a
  rw [hset] at ha
  change n < 3 * VegaDegree dY dR f v at ha
  have cast : (n : ℚ) < 3 * (VegaDegree dY dR f v : ℚ) := by exact_mod_cast ha
  linarith

private theorem border_cap {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (h : VegaBlowup G dY dR f) (hm : OneThirdMinimumDegree G) :
    let total := VegaBorderSize f .red + VegaBorderSize f .blue + VegaBorderSize f .green
    (total : ℚ) ≤ (n : ℚ) / 3 + (VegaClassSize f .apexX + VegaClassSize f .apexY : ℚ) ∧
      (dY = false → (total : ℚ) ≤ (n : ℚ) / 3) := by
  have hx := min_degree h hm .apexX trivial
  change (n : ℚ) / 3 ≤ VegaDegree dY dR f (apex false) at hx
  rw [apex_degree dY dR f h.1 false trivial] at hx
  change (n : ℚ) / 3 ≤ side_size f true at hx
  have part := congrArg (fun m : ℕ => (m : ℚ)) (size_partition f)
  push_cast at part
  have cr := min_degree h hm (.cycleX .red) trivial
  have cb := min_degree h hm (.cycleX .blue) trivial
  have cg := min_degree h hm (.cycleX .green) trivial
  have dr := congrArg (fun m : ℕ => (m : ℚ)) (degree_and_class dY dR f h.1 false .red)
  have db := congrArg (fun m : ℕ => (m : ℚ)) (degree_and_class dY dR f h.1 false .blue)
  have dg := congrArg (fun m : ℕ => (m : ℚ)) (degree_and_class dY dR f h.1 false .green)
  push_cast at dr db dg
  have hy : (side_size f false : ℚ) =
      VegaClassSize f .apexX + VegaClassSize f (.cycleY .red) +
      VegaClassSize f (.cycleY .blue) + VegaClassSize f (.cycleY .green) := by
    unfold side_size
    push_cast
    rfl
  simp [cycle] at dr db dg
  dsimp only
  push_cast
  refine ⟨?_, ?_⟩
  · have nonneg : 0 ≤ (VegaClassSize f .apexY : ℚ) := by positivity
    linarith
  · intro hd
    have allowed : VegaAllowed dY dR (apex true : VegaVertex i) := hd
    have hymin := min_degree h hm (apex true) allowed
    rw [apex_degree dY dR f h.1 true allowed] at hymin
    change (n : ℚ) / 3 ≤ side_size f false at hymin
    linarith

private theorem border_degree_count {n i : ℕ} (dY dR : Bool) (f : Fin n → VegaVertex i)
    (ha : ∀ u, VegaAllowed dY dR (f u))
    (c : VegaColor) (v : VegaVertex i) (hv : VegaAllowed dY dR v)
    (hcolor : VegaBorderColor v = some c) :
    VegaDegree dY dR f v + VegaDegree dY dR f (.cycleX c) +
      VegaDegree dY dR f (.cycleY c) +
      {u | (VegaBorderColor (f u)).isSome ∧ VegaBorderColor (f u) ≠ some c ∧
        ¬ VegaAdj dY dR v (f u)}.ncard =
    n + VegaBorderSize f c := by
  classical
  have hone : n = ∑ _u : Fin n, (1 : ℕ) := by simp
  conv_rhs =>
    arg 1
    rw [hone]
  unfold VegaDegree VegaBorderSize
  simp_rw [ncard_eq_indicator_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  cases v <;> simp [VegaBorderColor] at hcolor
  all_goals
    subst c
    have hu := ha u
    clear ha
    cases hf : f u <;> simp_all [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor]
  all_goals first | (split_ifs <;> omega) | (rename_i col; cases col <;> simp_all)

private theorem comparison {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (h : VegaBlowup G dY dR f) (hm : OneThirdMinimumDegree G)
    (c : VegaColor) (v : VegaVertex i) (hv : VegaAllowed dY dR v)
    (hc : VegaBorderColor v = some c)
    (missed : {u | (VegaBorderColor (f u)).isSome ∧ VegaBorderColor (f u) ≠ some c ∧
      ¬ VegaAdj dY dR v (f u)} = {u | VegaBorderColor (f u) = some .green}) :
    (VegaBorderSize f .green : ℚ) + VegaColorSlack dY dR f c ≤ VegaBorderSize f c ∧
      VegaClassSize f (.cycleX .green) ≤ VegaClassSize f (.cycleX c) ∧
      VegaClassSize f (.cycleY .green) ≤ VegaClassSize f (.cycleY c) := by
  have hcount := border_degree_count dY dR f h.1 c v hv hc
  rw [missed] at hcount
  change _ + VegaBorderSize f .green = _ at hcount
  have equation := congrArg (fun x : ℕ => (x : ℚ)) hcount
  push_cast at equation
  have degreeMin := min_degree h hm v hv
  have one_side (side : Bool) :
      VegaClassSize f (cycle side .green) ≤ VegaClassSize f (cycle side c) := by
    have cs := congrArg (fun x : ℕ => (x : ℚ)) (degree_and_class dY dR f h.1 side c)
    have gs := congrArg (fun x : ℕ => (x : ℚ)) (degree_and_class dY dR f h.1 side .green)
    push_cast at cs gs
    have otherC := min_degree h hm (cycle side c) (by cases side <;> trivial)
    have otherG := min_degree h hm (cycle (!side) .green) (by cases side <;> trivial)
    suffices (VegaClassSize f (cycle side .green) : ℚ) ≤ VegaClassSize f (cycle side c) from
      by exact_mod_cast this
    cases side
    · change (VegaClassSize f (.cycleY .green) : ℚ) ≤ (VegaClassSize f (.cycleY c) : ℚ)
      simp [cycle] at cs gs otherC otherG
      linarith
    · change (VegaClassSize f (.cycleX .green) : ℚ) ≤ (VegaClassSize f (.cycleX c) : ℚ)
      simp [cycle] at cs gs otherC otherG
      linarith
  refine ⟨?_, one_side true, one_side false⟩
  unfold VegaColorSlack VegaSlack
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f h hm
  let maxBlue : Fin i := ⟨i - 1, by omega⟩
  let redZero : Fin i := ⟨0, by omega⟩
  obtain ⟨cap, capY⟩ := border_cap h hm
  refine ⟨cap, capY, ?_, ?_⟩
  · apply comparison h hm .blue (.blue maxBlue) trivial rfl
    ext u
    have hu := h.1 u
    cases hf : f u <;> simp_all [VegaBorderColor, VegaAdj, VegaAllowed, VegaForward]
    all_goals simp [maxBlue, Fin.le_def] <;> omega
  · intro hd
    apply comparison h hm .red (.red redZero) (Or.inl hd) rfl
    ext u
    cases hf : f u <;> simp [hf, VegaBorderColor, VegaAdj, VegaAllowed, VegaForward, hd, redZero]
    all_goals exact Nat.zero_le _
