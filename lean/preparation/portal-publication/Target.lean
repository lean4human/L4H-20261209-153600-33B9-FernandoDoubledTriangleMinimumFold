import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-- The three barycentric axes of the triangular grid. -/
inductive FernandoDoubledTriangle.Axis where
  | x | y | z
  deriving DecidableEq

instance : Fintype FernandoDoubledTriangle.Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> simp

/-- A triple of nonnegative barycentric coordinates summing to `n - offset`.
The additive constraint excludes down faces when `n = 1`. -/
@[ext] structure FernandoDoubledTriangle.Point (n offset : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  total : x + y + z + offset = n
  deriving DecidableEq

noncomputable instance (n d : ℕ) : Fintype (FernandoDoubledTriangle.Point n d) :=
  Fintype.ofInjective (fun p : FernandoDoubledTriangle.Point n d =>
    ((⟨p.x, by have := p.total; omega⟩ : Fin (n+1)),
     (⟨p.y, by have := p.total; omega⟩ : Fin (n+1)))) (by
      intro p q h
      have hx := congrArg (fun a : Fin (n+1) × Fin (n+1) => a.1.val) h
      have hy := congrArg (fun a : Fin (n+1) × Fin (n+1) => a.2.val) h
      change p.x = q.x at hx
      change p.y = q.y at hy
      have := p.total
      have := q.total
      exact FernandoDoubledTriangle.Point.ext hx hy (by omega))

def FernandoDoubledTriangle.Point.coord {n d : ℕ} (p : FernandoDoubledTriangle.Point n d) : FernandoDoubledTriangle.Axis → ℕ
  | .x => p.x
  | .y => p.y
  | .z => p.z

/-- A unit cell in one planar subdivision. -/
abbrev FernandoDoubledTriangle.Cell (n : ℕ) := FernandoDoubledTriangle.Point n 1 ⊕ FernandoDoubledTriangle.Point n 2

/-- The sheet is `false` on the front and `true` on the back. -/
abbrev FernandoDoubledTriangle.Face (n : ℕ) := Bool × FernandoDoubledTriangle.Cell n

abbrev FernandoDoubledTriangle.Coloring (n : ℕ) := FernandoDoubledTriangle.Face n → Bool

abbrev FernandoDoubledTriangle.up {n : ℕ} (s : Bool) (p : FernandoDoubledTriangle.Point n 1) : FernandoDoubledTriangle.Face n := (s, .inl p)
abbrev FernandoDoubledTriangle.down {n : ℕ} (s : Bool) (p : FernandoDoubledTriangle.Point n 2) : FernandoDoubledTriangle.Face n := (s, .inr p)

/-- Boundary points belong to both sheets after gluing. -/
def FernandoDoubledTriangle.Point.boundary {n : ℕ} (p : FernandoDoubledTriangle.Point n 0) : Prop := p.x = 0 ∨ p.y = 0 ∨ p.z = 0

instance {n : ℕ} (p : FernandoDoubledTriangle.Point n 0) : Decidable p.boundary := by unfold FernandoDoubledTriangle.Point.boundary; infer_instance

def FernandoDoubledTriangle.bump (a b : FernandoDoubledTriangle.Axis) : ℕ := if a = b then 1 else 0
def FernandoDoubledTriangle.bumpPair (a b : FernandoDoubledTriangle.Axis) : ℕ := if a = b then 0 else 1

def FernandoDoubledTriangle.atUp {n : ℕ} (v : FernandoDoubledTriangle.Point n 0) (s : Bool) (a : FernandoDoubledTriangle.Axis) : Option (FernandoDoubledTriangle.Face n) :=
  if h : 0 < v.coord a then
    some (FernandoDoubledTriangle.up s ⟨v.x - FernandoDoubledTriangle.bump a .x, v.y - FernandoDoubledTriangle.bump a .y, v.z - FernandoDoubledTriangle.bump a .z,
      by have := v.total; cases a <;> simp [FernandoDoubledTriangle.bump, FernandoDoubledTriangle.Point.coord] at * <;> omega⟩)
  else none

def FernandoDoubledTriangle.atDown {n : ℕ} (v : FernandoDoubledTriangle.Point n 0) (s : Bool) (a : FernandoDoubledTriangle.Axis) : Option (FernandoDoubledTriangle.Face n) :=
  if h : FernandoDoubledTriangle.bumpPair a .x ≤ v.x ∧ FernandoDoubledTriangle.bumpPair a .y ≤ v.y ∧ FernandoDoubledTriangle.bumpPair a .z ≤ v.z then
    some (FernandoDoubledTriangle.down s ⟨v.x - FernandoDoubledTriangle.bumpPair a .x, v.y - FernandoDoubledTriangle.bumpPair a .y, v.z - FernandoDoubledTriangle.bumpPair a .z,
      by have := v.total; cases a <;> simp [FernandoDoubledTriangle.bumpPair] at * <;> omega⟩)
  else none

def FernandoDoubledTriangle.sheetCorners {n : ℕ} (v : FernandoDoubledTriangle.Point n 0) (s : Bool) : List (FernandoDoubledTriangle.Face n) :=
  [FernandoDoubledTriangle.atUp v s .x, FernandoDoubledTriangle.atUp v s .y, FernandoDoubledTriangle.atUp v s .z,
    FernandoDoubledTriangle.atDown v s .x, FernandoDoubledTriangle.atDown v s .y, FernandoDoubledTriangle.atDown v s .z].filterMap id

/-- The incident face corners. Boundary points combine both sheets. Each
interior point checks its own sheet. -/
def FernandoDoubledTriangle.incidentCorners {n : ℕ} (v : FernandoDoubledTriangle.Point n 0) (s : Bool) : List (FernandoDoubledTriangle.Face n) :=
  if v.boundary then FernandoDoubledTriangle.sheetCorners v false ++ FernandoDoubledTriangle.sheetCorners v true else FernandoDoubledTriangle.sheetCorners v s

def FernandoDoubledTriangle.black {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) (faces : List (FernandoDoubledTriangle.Face n)) : Int :=
  faces.countP C

def FernandoDoubledTriangle.white {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) (faces : List (FernandoDoubledTriangle.Face n)) : Int :=
  faces.countP (fun f => !C f)

/-- At each quotient vertex, including each sheet interior vertex, the number
of black corners minus the number of white corners is divisible by three. -/
def FernandoDoubledTriangle.Good {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) : Prop :=
  ∀ v s, (3 : Int) ∣ (FernandoDoubledTriangle.black C (FernandoDoubledTriangle.incidentCorners v s) - FernandoDoubledTriangle.white C (FernandoDoubledTriangle.incidentCorners v s))

/-- An edge is the up triangle and its omitted corner. At both endpoints,
the coordinate on the omitted corner's axis has the same value. A positive
value gives one edge on each sheet. A zero value gives one seam edge,
represented with sheet `false`. -/
abbrev FernandoDoubledTriangle.Edge (n : ℕ) :=
  { p : FernandoDoubledTriangle.Point n 1 × FernandoDoubledTriangle.Axis × Bool // p.1.coord p.2.1 = 0 → p.2.2 = false }

instance {n : ℕ} (p : FernandoDoubledTriangle.Point n 1 × FernandoDoubledTriangle.Axis × Bool) :
    Decidable (p.1.coord p.2.1 = 0 → p.2.2 = false) := inferInstance

def FernandoDoubledTriangle.below {n : ℕ} (p : FernandoDoubledTriangle.Point n 1) (a : FernandoDoubledTriangle.Axis) (h : p.coord a ≠ 0) : FernandoDoubledTriangle.Point n 2 :=
  ⟨p.x - FernandoDoubledTriangle.bump a .x, p.y - FernandoDoubledTriangle.bump a .y, p.z - FernandoDoubledTriangle.bump a .z,
    by have := p.total; cases a <;> simp [FernandoDoubledTriangle.bump, FernandoDoubledTriangle.Point.coord] at * <;> omega⟩

/-- The two faces incident to the edge. -/
def FernandoDoubledTriangle.edgeFaces {n : ℕ} (e : FernandoDoubledTriangle.Edge n) : FernandoDoubledTriangle.Face n × FernandoDoubledTriangle.Face n :=
  let (p, a, s) := e.val
  (FernandoDoubledTriangle.up s p, if h : p.coord a = 0 then FernandoDoubledTriangle.up true p else FernandoDoubledTriangle.down s (FernandoDoubledTriangle.below p a h))

/-- An edge is folded when its incident faces have different colors. -/
def FernandoDoubledTriangle.Fold {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) (e : FernandoDoubledTriangle.Edge n) : Prop :=
  C (FernandoDoubledTriangle.edgeFaces e).1 ≠ C (FernandoDoubledTriangle.edgeFaces e).2

instance {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) (e : FernandoDoubledTriangle.Edge n) : Decidable (FernandoDoubledTriangle.Fold C e) := by
  unfold FernandoDoubledTriangle.Fold
  infer_instance

noncomputable def FernandoDoubledTriangle.folds {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) : Finset (FernandoDoubledTriangle.Edge n) := Finset.univ.filter (FernandoDoubledTriangle.Fold C)

/-- The total number of folds in the glued subdivision. -/
noncomputable def FernandoDoubledTriangle.foldCount {n : ℕ} (C : FernandoDoubledTriangle.Coloring n) : ℕ := (FernandoDoubledTriangle.folds C).card

/-- Fernando, Dhananjaya, Ranasinghe and Priyadarshani, §6, second question.
    The two minimum-fold good colorings on the labeled sheets are global color swaps. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ C : FernandoDoubledTriangle.Coloring n,
    (FernandoDoubledTriangle.Good C ∧ FernandoDoubledTriangle.foldCount C = 3 * n) ↔
      ∃ front : Bool, (∀ t : FernandoDoubledTriangle.Cell n, C (false, t) = front) ∧
        (∀ t : FernandoDoubledTriangle.Cell n, C (true, t) = !front)
