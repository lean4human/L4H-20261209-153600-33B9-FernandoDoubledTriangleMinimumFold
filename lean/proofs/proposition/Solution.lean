-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S0.FiniteGeometry.DoubledTriangleFolds

open D5.S0.FiniteGeometry

/- The two models enumerate the same coordinates, corners and edges. -/
private def axisEquiv : DoubledTriangleFolds.Axis ≃ FernandoDoubledTriangle.Axis where
  toFun | .x => .x | .y => .y | .z => .z
  invFun | .x => .x | .y => .y | .z => .z
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

private def pointEquiv {n d : ℕ} :
    DoubledTriangleFolds.Point n d ≃ FernandoDoubledTriangle.Point n d where
  toFun p := ⟨p.x, p.y, p.z, p.total⟩
  invFun p := ⟨p.x, p.y, p.z, p.total⟩
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

private theorem coord_pointEquiv {n d : ℕ} (p : DoubledTriangleFolds.Point n d)
    (a : DoubledTriangleFolds.Axis) :
    (pointEquiv p).coord (axisEquiv a) = p.coord a := by
  cases a <;> rfl

private def cellEquiv (n : ℕ) :
    DoubledTriangleFolds.Cell n ≃ FernandoDoubledTriangle.Cell n :=
  Equiv.sumCongr pointEquiv pointEquiv

private def faceEquiv (n : ℕ) :
    DoubledTriangleFolds.Face n ≃ FernandoDoubledTriangle.Face n :=
  (Equiv.refl Bool).prodCongr (cellEquiv n)

private def edgeEquiv {n : ℕ} :
    DoubledTriangleFolds.Edge n ≃ FernandoDoubledTriangle.Edge n where
  toFun e := ⟨(pointEquiv e.val.1, axisEquiv e.val.2.1, e.val.2.2), by
    change (pointEquiv e.val.1).coord (axisEquiv e.val.2.1) = 0 → e.val.2.2 = false
    simpa only [coord_pointEquiv] using e.property⟩
  invFun e := ⟨(pointEquiv.symm e.val.1, axisEquiv.symm e.val.2.1, e.val.2.2), by
    intro h
    apply e.property
    have hcoord := coord_pointEquiv (pointEquiv.symm e.val.1) (axisEquiv.symm e.val.2.1)
    simp only [Equiv.apply_symm_apply] at hcoord
    exact hcoord.trans h⟩
  left_inv e := by
    apply Subtype.ext
    change (pointEquiv.symm (pointEquiv e.val.1),
      axisEquiv.symm (axisEquiv e.val.2.1), e.val.2.2) = e.val
    simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv e := by
    apply Subtype.ext
    change (pointEquiv (pointEquiv.symm e.val.1),
      axisEquiv (axisEquiv.symm e.val.2.1), e.val.2.2) = e.val
    simp only [Equiv.apply_symm_apply] <;> rfl

private theorem atUp_transport {n : ℕ} (v : DoubledTriangleFolds.Point n 0)
    (s : Bool) (a : DoubledTriangleFolds.Axis) :
    (DoubledTriangleFolds.atUp v s a).map (faceEquiv n) =
      FernandoDoubledTriangle.atUp (pointEquiv v) s (axisEquiv a) := by
  by_cases h : 0 < v.coord a
  · have h' : 0 < (pointEquiv v).coord (axisEquiv a) := by simpa only [coord_pointEquiv] using h
    simp only [DoubledTriangleFolds.atUp, FernandoDoubledTriangle.atUp, dif_pos h, dif_pos h'] <;>
      cases a <;> rfl
  · have h' : ¬ 0 < (pointEquiv v).coord (axisEquiv a) := by simpa only [coord_pointEquiv] using h
    simp only [DoubledTriangleFolds.atUp, FernandoDoubledTriangle.atUp, dif_neg h, dif_neg h'] <;> rfl

private theorem atDown_transport {n : ℕ} (v : DoubledTriangleFolds.Point n 0)
    (s : Bool) (a : DoubledTriangleFolds.Axis) :
    (DoubledTriangleFolds.atDown v s a).map (faceEquiv n) =
      FernandoDoubledTriangle.atDown (pointEquiv v) s (axisEquiv a) := by
  have htest :
      (FernandoDoubledTriangle.bumpPair (axisEquiv a) .x ≤ (pointEquiv v).x ∧
        FernandoDoubledTriangle.bumpPair (axisEquiv a) .y ≤ (pointEquiv v).y ∧
        FernandoDoubledTriangle.bumpPair (axisEquiv a) .z ≤ (pointEquiv v).z) ↔
      (DoubledTriangleFolds.bumpPair a .x ≤ v.x ∧
        DoubledTriangleFolds.bumpPair a .y ≤ v.y ∧ DoubledTriangleFolds.bumpPair a .z ≤ v.z) := by
    cases a <;> rfl
  by_cases h : DoubledTriangleFolds.bumpPair a .x ≤ v.x ∧
      DoubledTriangleFolds.bumpPair a .y ≤ v.y ∧ DoubledTriangleFolds.bumpPair a .z ≤ v.z
  · simp only [DoubledTriangleFolds.atDown, FernandoDoubledTriangle.atDown,
      dif_pos h, dif_pos (htest.mpr h)] <;> cases a <;> rfl
  · have h' := fun hv => h (htest.mp hv)
    simp only [DoubledTriangleFolds.atDown, FernandoDoubledTriangle.atDown, dif_neg h, dif_neg h'] <;> rfl

private theorem map_filterMap_id {α β : Type} (f : α → β) (xs : List (Option α)) :
    (xs.filterMap id).map f = (xs.map (Option.map f)).filterMap id := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih
    | some a => exact congrArg (List.cons (f a)) ih

private theorem sheetCorners_transport {n : ℕ} (v : DoubledTriangleFolds.Point n 0) (s : Bool) :
    (DoubledTriangleFolds.sheetCorners v s).map (faceEquiv n) =
      FernandoDoubledTriangle.sheetCorners (pointEquiv v) s := by
  unfold DoubledTriangleFolds.sheetCorners FernandoDoubledTriangle.sheetCorners
  simp only [map_filterMap_id, List.map_cons, List.map_nil, atUp_transport, atDown_transport] <;> rfl

private theorem incidentCorners_transport {n : ℕ} (v : DoubledTriangleFolds.Point n 0) (s : Bool) :
    (DoubledTriangleFolds.incidentCorners v s).map (faceEquiv n) =
      FernandoDoubledTriangle.incidentCorners (pointEquiv v) s := by
  have hboundary : (pointEquiv v).boundary ↔ v.boundary := Iff.rfl
  by_cases h : v.boundary
  · simp only [DoubledTriangleFolds.incidentCorners, FernandoDoubledTriangle.incidentCorners,
      if_pos h, if_pos (hboundary.mpr h), List.map_append, sheetCorners_transport]
  · have h' : ¬ (pointEquiv v).boundary := fun hv => h (hboundary.mp hv)
    simp only [DoubledTriangleFolds.incidentCorners, FernandoDoubledTriangle.incidentCorners,
      if_neg h, if_neg h', sheetCorners_transport]

private theorem countP_transport {α β : Type} (f : α → β) (c : β → Bool) (xs : List α) :
    xs.countP (fun x => c (f x)) = (xs.map f).countP c := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.countP_cons, ih]

private theorem good_transport {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) :
    DoubledTriangleFolds.Good (fun f => C (faceEquiv n f)) ↔ FernandoDoubledTriangle.Good C := by
  let pulled : DoubledTriangleFolds.Coloring n := fun f => C (faceEquiv n f)
  have h (v : DoubledTriangleFolds.Point n 0) (s : Bool) :
      (3 : Int) ∣ (DoubledTriangleFolds.black pulled (DoubledTriangleFolds.incidentCorners v s) -
        DoubledTriangleFolds.white pulled (DoubledTriangleFolds.incidentCorners v s)) ↔
      (3 : Int) ∣ (FernandoDoubledTriangle.black C (FernandoDoubledTriangle.incidentCorners (pointEquiv v) s) -
        FernandoDoubledTriangle.white C (FernandoDoubledTriangle.incidentCorners (pointEquiv v) s)) := by
    unfold DoubledTriangleFolds.black DoubledTriangleFolds.white
      FernandoDoubledTriangle.black FernandoDoubledTriangle.white
    rw [countP_transport (faceEquiv n) C (DoubledTriangleFolds.incidentCorners v s),
      countP_transport (faceEquiv n) (fun f => !C f) (DoubledTriangleFolds.incidentCorners v s),
      incidentCorners_transport]
  unfold DoubledTriangleFolds.Good FernandoDoubledTriangle.Good
  constructor
  · intro hg v s
    simpa only [Equiv.apply_symm_apply] using (h (pointEquiv.symm v) s).mp (hg _ s)
  · intro hg v s
    exact (h v s).mpr (hg _ s)

private theorem edgeFaces_transport {n : ℕ} (e : DoubledTriangleFolds.Edge n) :
    (faceEquiv n (DoubledTriangleFolds.edgeFaces e).1,
      faceEquiv n (DoubledTriangleFolds.edgeFaces e).2) =
      FernandoDoubledTriangle.edgeFaces (edgeEquiv e) := by
  rcases e with ⟨⟨p, a, s⟩, h⟩
  change (faceEquiv n (DoubledTriangleFolds.up s p),
    faceEquiv n (if hz : p.coord a = 0 then DoubledTriangleFolds.up true p
      else DoubledTriangleFolds.down s (DoubledTriangleFolds.below p a hz))) =
    (FernandoDoubledTriangle.up s (pointEquiv p),
      if hz : (pointEquiv p).coord (axisEquiv a) = 0 then FernandoDoubledTriangle.up true (pointEquiv p)
      else FernandoDoubledTriangle.down s (FernandoDoubledTriangle.below (pointEquiv p) (axisEquiv a) hz))
  by_cases hz : p.coord a = 0
  · have hz' : (pointEquiv p).coord (axisEquiv a) = 0 := by simpa only [coord_pointEquiv] using hz
    simp only [dif_pos hz, dif_pos hz'] <;> rfl
  · have hz' : (pointEquiv p).coord (axisEquiv a) ≠ 0 := by simpa only [coord_pointEquiv] using hz
    simp only [dif_neg hz, dif_neg hz'] <;> cases a <;> rfl

private theorem fold_transport {n : ℕ} (C : FernandoDoubledTriangle.Coloring n)
    (e : DoubledTriangleFolds.Edge n) :
    DoubledTriangleFolds.Fold (fun f => C (faceEquiv n f)) e ↔
      FernandoDoubledTriangle.Fold C (edgeEquiv e) := by
  have hfront := congrArg Prod.fst (edgeFaces_transport e)
  have hback := congrArg Prod.snd (edgeFaces_transport e)
  change faceEquiv n (DoubledTriangleFolds.edgeFaces e).1 = _ at hfront
  change faceEquiv n (DoubledTriangleFolds.edgeFaces e).2 = _ at hback
  change C (faceEquiv n (DoubledTriangleFolds.edgeFaces e).1) ≠
      C (faceEquiv n (DoubledTriangleFolds.edgeFaces e).2) ↔
    C (FernandoDoubledTriangle.edgeFaces (edgeEquiv e)).1 ≠
      C (FernandoDoubledTriangle.edgeFaces (edgeEquiv e)).2
  rw [hfront, hback]

private theorem foldCount_transport {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) :
    DoubledTriangleFolds.foldCount (fun f => C (faceEquiv n f)) =
      FernandoDoubledTriangle.foldCount C := by
  unfold DoubledTriangleFolds.foldCount FernandoDoubledTriangle.foldCount
  have hmap : (DoubledTriangleFolds.folds (fun f => C (faceEquiv n f))).map edgeEquiv.toEmbedding =
      FernandoDoubledTriangle.folds C := by
    ext e
    simp only [Finset.mem_map, DoubledTriangleFolds.folds, FernandoDoubledTriangle.folds,
      Finset.mem_filter, Finset.mem_univ, true_and]
    change (∃ u : DoubledTriangleFolds.Edge n,
      DoubledTriangleFolds.Fold (fun f => C (faceEquiv n f)) u ∧ edgeEquiv u = e) ↔
      FernandoDoubledTriangle.Fold C e
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (fold_transport C u).mp hu
    · intro he
      refine ⟨edgeEquiv.symm e, (fold_transport C _).mpr ?_, edgeEquiv.apply_symm_apply e⟩
      simpa only [Equiv.apply_symm_apply] using he
  rw [← hmap, Finset.card_map]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn C
  have h := DoubledTriangleFolds.minimum_fold_uniqueness hn (fun f => C (faceEquiv n f))
  rw [good_transport C, foldCount_transport C] at h
  refine h.trans ?_
  constructor
  · rintro ⟨front, hf, hb⟩
    refine ⟨front, ?_, ?_⟩
    · intro t
      have ht := hf ((cellEquiv n).symm t)
      change C (false, cellEquiv n ((cellEquiv n).symm t)) = front at ht
      simpa only [Equiv.apply_symm_apply] using ht
    · intro t
      have ht := hb ((cellEquiv n).symm t)
      change C (true, cellEquiv n ((cellEquiv n).symm t)) = !front at ht
      simpa only [Equiv.apply_symm_apply] using ht
  · rintro ⟨front, hf, hb⟩
    exact ⟨front, fun t => hf (cellEquiv n t), fun t => hb (cellEquiv n t)⟩
