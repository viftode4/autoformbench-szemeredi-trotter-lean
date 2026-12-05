import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Sym.Sym2
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

-- GridApproximation
section

noncomputable section

namespace GridApproximation

open scoped NNReal ENNReal

abbrev GridPoint := ℤ × ℤ
abbrev Plane := ℝ × ℝ

def grid : SimpleGraph GridPoint :=
  SimpleGraph.fromRel fun p q =>
    (p.1 = q.1 ∧ |p.2 - q.2| ≤ 1) ∨ (p.2 = q.2 ∧ |p.1 - q.1| ≤ 1)

def round (x : Plane) : GridPoint := (⌊x.1⌋, ⌊x.2⌋)

def point (p : GridPoint) : Plane := (p.1, p.2)

private theorem abs_floor_sub_floor_le_one {x y : ℝ} (h : |x - y| < 1) :
    |⌊x⌋ - ⌊y⌋| ≤ (1 : ℤ) := by
  obtain ⟨hl, hh⟩ := abs_lt.mp h
  have hx := Int.floor_le x
  have hy := Int.floor_le y
  have hx' := Int.lt_floor_add_one x
  have hy' := Int.lt_floor_add_one y
  apply abs_le.mpr
  constructor
  · have h' : (-(2 : ℝ)) < (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by linarith
    have h'' : -(2 : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast h'
    omega
  · have h' : (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) < 2 := by linarith
    have h'' : ⌊x⌋ - ⌊y⌋ < (2 : ℤ) := by exact_mod_cast h'
    omega

private theorem abs_self_sub_floor_lt_one (x : ℝ) : |x - (⌊x⌋ : ℝ)| < 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)

theorem dist_point_round_lt_one (x : Plane) : dist x (point (round x)) < 1 := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨abs_self_sub_floor_lt_one x.1, abs_self_sub_floor_lt_one x.2⟩

/-- Two sufficiently close points round to grid vertices joined by at most two
axis-parallel steps, both of whose endpoints lie within distance two of the first point. -/
theorem round_reachable_local {x y : Plane} (h : dist x y < 1)
    {S : Set GridPoint} (hS : ∀ p : GridPoint, dist x (point p) < 2 → p ∈ S) :
    ∃ (hx : round x ∈ S) (hy : round y ∈ S),
      (grid.induce S).Reachable ⟨round x, hx⟩ ⟨round y, hy⟩ := by
  have hxy := h
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hxy
  let z : GridPoint := ((round y).1, (round x).2)
  have hz : dist x (point z) < 2 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    change |x.1 - (⌊y.1⌋ : ℝ)| < 2 ∧ |x.2 - (⌊x.2⌋ : ℝ)| < 2
    refine ⟨?_, (abs_self_sub_floor_lt_one x.2).trans (by norm_num)⟩
    calc
      |x.1 - (⌊y.1⌋ : ℝ)| = |(x.1 - y.1) + (y.1 - (⌊y.1⌋ : ℝ))| := by ring_nf
      _ ≤ |x.1 - y.1| + |y.1 - (⌊y.1⌋ : ℝ)| := abs_add_le _ _
      _ < 2 := by linarith [hxy.1, abs_self_sub_floor_lt_one y.1]
  have hx := hS _ ((dist_point_round_lt_one x).trans (by norm_num))
  have hy := hS _ ((dist_triangle x y _).trans_lt (by linarith [dist_point_round_lt_one y]))
  have hzs := hS z hz
  let X : S := ⟨round x, hx⟩
  let Y : S := ⟨round y, hy⟩
  let Z : S := ⟨z, hzs⟩
  have step {a b : S}
      (hadj : (a.val.1 = b.val.1 ∧ |a.val.2 - b.val.2| ≤ 1) ∨
        (a.val.2 = b.val.2 ∧ |a.val.1 - b.val.1| ≤ 1)) :
      (grid.induce S).Reachable a b := by
    by_cases he : a = b
    · subst b
      exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      exact ⟨fun h => he (Subtype.ext h), Or.inl hadj⟩
  refine ⟨hx, hy, (step (a := X) (b := Z) ?_).trans (step (a := Z) (b := Y) ?_)⟩
  · exact Or.inr ⟨rfl, abs_floor_sub_floor_le_one hxy.1⟩
  · exact Or.inl ⟨rfl, abs_floor_sub_floor_le_one hxy.2⟩

/-- A preconnected planar set stays connected after rounding if all grid
points within distance two of the set are permitted as intermediate steps. -/
theorem round_reachable_of_isPreconnected {U : Set Plane} (hU : IsPreconnected U)
    {S : Set GridPoint} (hS : ∀ x ∈ U, ∀ p : GridPoint, dist x (point p) < 2 → p ∈ S)
    {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (hx' : round x ∈ S) (hy' : round y ∈ S),
      (grid.induce S).Reachable ⟨round x, hx'⟩ ⟨round y, hy'⟩ := by
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  let f (z : U) : S := ⟨round z.val, hS z.val z.property _
    ((dist_point_round_lt_one z.val).trans (by norm_num))⟩
  let a : U := ⟨x, hx⟩
  let b : U := ⟨y, hy⟩
  let C : Set U := {z | (grid.induce S).Reachable (f a) (f z)}
  have local_step {p q : U} (h : dist q p < 1) :
      (grid.induce S).Reachable (f p) (f q) := by
    have hpq : dist p.val q.val < 1 := by rw [dist_comm]; exact h
    obtain ⟨_, _, hr⟩ := round_reachable_local hpq (hS _ p.property)
    exact hr
  have hopen : IsOpen C := Metric.isOpen_iff.mpr (by
    intro p hp
    exact ⟨1, zero_lt_one, fun q hq => hp.trans (local_step hq)⟩)
  have hopenCompl : IsOpen Cᶜ := Metric.isOpen_iff.mpr (by
    intro p hp
    exact ⟨1, zero_lt_one, fun q hq hqc => hp (hqc.trans (local_step hq).symm)⟩)
  have hall := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hopenCompl, hopen⟩
    (show C.Nonempty from ⟨a, SimpleGraph.Reachable.rfl⟩)
  have hb : b ∈ C := by rw [hall]; exact Set.mem_univ b
  exact ⟨(f a).property, (f b).property, hb⟩

/-- Assign a single positive clearance to all disjoint pairs in a finite
family of compact sets, leaving intersecting pairs unconstrained. -/
theorem exists_uniform_clearance {I : Type*} [Finite I] (K : I → Set Plane)
    (hK : ∀ i, IsCompact (K i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, Disjoint (K i) (K j) →
      ∀ x ∈ K i, ∀ y ∈ K j, r < dist x y := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  have pairBound (ij : I × I) : ∃ r : ℝ≥0, 0 < r ∧
      (Disjoint (K ij.1) (K ij.2) →
        ∀ x ∈ K ij.1, ∀ y ∈ K ij.2, (r : ℝ≥0∞) < edist x y) := by
    by_cases h : Disjoint (K ij.1) (K ij.2)
    · obtain ⟨r, hr, hp⟩ :=
        Metric.exists_pos_forall_lt_edist (hK _ ) (hK _).isClosed h
      exact ⟨r, hr, fun _ => hp⟩
    · exact ⟨1, zero_lt_one, fun hc => (h hc).elim⟩
  choose r hr hpair using pairBound
  by_cases hI : Nonempty I
  · have hne : (Finset.univ : Finset (I × I)).Nonempty :=
      ⟨(hI.some, hI.some), Finset.mem_univ _⟩
    obtain ⟨ij, _, hmin⟩ := Finset.exists_min_image _ r hne
    refine ⟨r ij, by exact_mod_cast hr ij, ?_⟩
    intro i j hd x hx y hy
    have hbound := (ENNReal.coe_le_coe.mpr (hmin (i, j) (Finset.mem_univ _))).trans_lt
      (hpair (i, j) hd x hx y hy)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hbound
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hbound
  · exact ⟨1, zero_lt_one, fun i => (hI ⟨i⟩).elim⟩

private def dilate (k : ℝ) (x : Plane) : Plane := (k * x.1, k * x.2)

private theorem dist_dilate (k : ℝ) (hk : 0 ≤ k) (x y : Plane) :
    dist (dilate k x) (dilate k y) = k * dist x y := by
  simp only [Prod.dist_eq, Real.dist_eq, dilate, ← mul_sub, abs_mul, abs_of_nonneg hk]
  exact (mul_max_of_nonneg _ _ hk).symm

/-- A finite family of connected compact plane sets can be represented by
connected subsets of one square grid, preserving its intersection graph. -/
theorem exists_grid_representation {I : Type*} [Finite I] (K : I → Set Plane)
    (hK : ∀ i, IsCompact (K i)) (hconn : ∀ i, IsConnected (K i)) :
    ∃ B : I → Set GridPoint, (∀ i, (B i).Finite ∧ (grid.induce (B i)).Connected) ∧
      ∀ i j, Disjoint (B i) (B j) ↔ Disjoint (K i) (K j) := by
  classical
  obtain ⟨r, hr, hsep⟩ := exists_uniform_clearance K hK
  let k := 4 / r
  have hk : 0 < k := by dsimp [k]; positivity
  have hkr : k * r = 4 := div_mul_cancel₀ _ hr.ne'
  let U (i : I) := dilate k '' K i
  have hU (i : I) : IsConnected (U i) :=
    (hconn i).image _ (by unfold dilate; fun_prop)
  let S (i : I) : Set GridPoint := {p | ∃ x ∈ U i, dist x (point p) < 2}
  let toGrid (i : I) (x : U i) : S i :=
    ⟨round x.val, x.val, x.property, (dist_point_round_lt_one _).trans (by norm_num)⟩
  let start (i : I) : U i := ⟨(hU i).1.some, (hU i).1.some_mem⟩
  let C (i : I) := (grid.induce (S i)).connectedComponentMk (toGrid i (start i))
  let B (i : I) := Subtype.val '' (C i).supp
  have hround (i : I) (x : U i) : round x.val ∈ B i := by
    refine ⟨toGrid i x, ?_, rfl⟩
    obtain ⟨_, _, h⟩ := round_reachable_of_isPreconnected (hU i).2
      ((fun z hz p hp => ⟨z, hz, hp⟩) :
        ∀ z ∈ U i, ∀ p : GridPoint, dist z (point p) < 2 → p ∈ S i)
      (start i).property x.property
    exact SimpleGraph.ConnectedComponent.eq.mpr h.symm
  have hconnB (i : I) : (grid.induce (B i)).Connected := by
    let f : (C i).toSimpleGraph →g grid.induce (B i) :=
      { toFun := fun p => ⟨p.val.val, p.val, p.property, rfl⟩
        map_rel' := id }
    apply (SimpleGraph.ConnectedComponent.connected_toSimpleGraph (C i)).map f
    rintro ⟨p, q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩
  have hfinite (i : I) : (B i).Finite := by
    have hc : IsCompact (U i) := (hK i).image (by unfold dilate; fun_prop)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hc.isBounded
    let N : ℤ := ⌈R + 2⌉
    have hN : R + 2 ≤ (N : ℝ) := Int.le_ceil _
    have hBox : Set.Finite (Set.Icc (-N) N ×ˢ Set.Icc (-N) N) :=
      (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    apply hBox.subset
    rintro p ⟨q, _, rfl⟩
    obtain ⟨x, hx, hq⟩ := q.property
    have hdist : dist (point q.val) (0 : Plane) ≤ (N : ℝ) := by
      have hxR := Metric.mem_closedBall.mp (hR hx)
      have hd := dist_triangle (point q.val) x 0
      rw [dist_comm (point q.val) x] at hd
      linarith
    change dist (point q.val) ((0 : ℝ), (0 : ℝ)) ≤ (N : ℝ) at hdist
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, point,
      max_le_iff] at hdist
    obtain ⟨h₁, h₂⟩ := hdist
    obtain ⟨hl, hr⟩ := abs_le.mp h₁
    obtain ⟨hl', hr'⟩ := abs_le.mp h₂
    exact ⟨⟨by exact_mod_cast hl, by exact_mod_cast hr⟩,
      ⟨by exact_mod_cast hl', by exact_mod_cast hr'⟩⟩
  refine ⟨B, fun i => ⟨hfinite i, hconnB i⟩, fun i j => ?_⟩
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro hd x hx hj
    exact hd (hround i ⟨dilate k x, x, hx, rfl⟩) (hround j ⟨dilate k x, x, hj, rfl⟩)
  · intro hd p hp hq
    obtain ⟨⟨pp, x, hx, hp'⟩, _, heq⟩ := hp
    change pp = p at heq
    subst pp
    obtain ⟨⟨pq, y, hy, hq'⟩, _, heq⟩ := hq
    change pq = p at heq
    subst pq
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab := hsep i j (Set.disjoint_left.mpr hd) a ha b hb
    have hlt : dist (dilate k a) (dilate k b) < 4 :=
      (dist_triangle _ (point p) _).trans_lt (by linarith [dist_comm (point p) (dilate k b)])
    rw [dist_dilate _ hk.le, ← hkr] at hlt
    exact (mul_lt_mul_of_pos_left hab hk).not_gt hlt

end GridApproximation

#print axioms GridApproximation.round_reachable_of_isPreconnected

#print axioms GridApproximation.exists_uniform_clearance

#print axioms GridApproximation.exists_grid_representation
end

end

-- ArcGridModel
section

noncomputable section

namespace ArcGridModel

open Set Function GridApproximation

variable {V E : Type*}

private def leftCut : unitInterval := ⟨1 / 3, by norm_num [Set.mem_Icc]⟩
private def rightCut : unitInterval := ⟨2 / 3, by norm_num [Set.mem_Icc]⟩

private theorem cut_bounds :
    0 < leftCut ∧ leftCut < rightCut ∧ rightCut < 1 := by
  change (0 : ℝ) < 1 / 3 ∧ (1 : ℝ) / 3 < 2 / 3 ∧ (2 : ℝ) / 3 < 1
  norm_num

variable (ends : E → V × V) (pos : V → Plane)
variable (arc : ∀ e, Path (pos (ends e).1) (pos (ends e).2))

/-- The portion near a specified endpoint of an edge. -/
private def tip (e : E) (i : Bool) : Set Plane :=
  arc e '' (if i then Icc rightCut 1 else Icc 0 leftCut)

private def vertexAt (e : E) (i : Bool) : V := if i then (ends e).2 else (ends e).1

private theorem tip_has_vertex (e : E) (i : Bool) :
    pos (vertexAt ends e i) ∈ tip ends pos arc e i := by
  cases i
  · exact ⟨0, ⟨le_rfl, cut_bounds.1.le⟩, (arc e).source⟩
  · exact ⟨1, ⟨cut_bounds.2.2.le, le_rfl⟩, (arc e).target⟩

private theorem tip_compact_connected (e : E) (i : Bool) :
    IsCompact (tip ends pos arc e i) ∧ IsConnected (tip ends pos arc e i) := by
  cases i
  · exact ⟨isCompact_Icc.image (arc e).continuous,
      (isConnected_Icc cut_bounds.1.le).image _ (arc e).continuous.continuousOn⟩
  · exact ⟨isCompact_Icc.image (arc e).continuous,
      (isConnected_Icc cut_bounds.2.2.le).image _ (arc e).continuous.continuousOn⟩

private def star (v : V) : Set Plane :=
  {pos v} ∪ ⋃ s : {p : E × Bool // vertexAt ends p.1 p.2 = v},
    tip ends pos arc s.val.1 s.val.2

private def middle (e : E) : Set Plane := arc e '' Icc leftCut rightCut

variable [Finite E] in
private theorem star_compact_connected (v : V) :
    IsCompact (star ends pos arc v) ∧ IsConnected (star ends pos arc v) := by
  constructor
  · exact isCompact_singleton.union (isCompact_iUnion fun s =>
      (tip_compact_connected ends pos arc s.val.1 s.val.2).1)
  · refine ⟨⟨pos v, Or.inl rfl⟩, isPreconnected_of_forall (pos v) ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact ⟨{pos v}, fun _ h => Or.inl h, rfl, hx, isPreconnected_singleton⟩
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      refine ⟨_, fun y hy => Or.inr (mem_iUnion.mpr ⟨s, hy⟩), ?_, hs,
        (tip_compact_connected ends pos arc s.val.1 s.val.2).2.isPreconnected⟩
      have h := tip_has_vertex ends pos arc s.val.1 s.val.2
      rw [s.property] at h
      exact h

private theorem middle_compact_connected (e : E) :
    IsCompact (middle ends pos arc e) ∧ IsConnected (middle ends pos arc e) :=
  ⟨isCompact_Icc.image (arc e).continuous,
    (isConnected_Icc cut_bounds.2.1.le).image _ (arc e).continuous.continuousOn⟩

private theorem star_cases {v : V} {x : Plane} (hx : x ∈ star ends pos arc v) :
    x = pos v ∨ ∃ (e : E) (i : Bool) (t : unitInterval),
      vertexAt ends e i = v ∧ t ∈ (if i then Icc rightCut 1 else Icc 0 leftCut) ∧ arc e t = x := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨⟨⟨e, i⟩, hv⟩, ⟨t, ht, ht'⟩⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨e, i, t, hv, ht, ht'⟩

private theorem tip_contains_at_cut (e : E) (i : Bool) :
    (star ends pos arc (vertexAt ends e i) ∩ middle ends pos arc e).Nonempty := by
  cases i
  · exact ⟨arc e leftCut, Or.inr (mem_iUnion.mpr
      ⟨⟨(e, false), rfl⟩, leftCut, ⟨cut_bounds.1.le, le_rfl⟩, rfl⟩),
      leftCut, ⟨le_rfl, cut_bounds.2.1.le⟩, rfl⟩
  · exact ⟨arc e rightCut, Or.inr (mem_iUnion.mpr
      ⟨⟨(e, true), rfl⟩, rightCut, ⟨le_rfl, cut_bounds.2.2.le⟩, rfl⟩),
      rightCut, ⟨cut_bounds.2.1.le, le_rfl⟩, rfl⟩

/-- Drawings whose distinct arcs meet only at shared endpoints give finite
connected grid sets for the vertices and edge connectors. -/
theorem exists_grid_model [Finite V] [Finite E]
    (hpos : Injective pos) (harc : ∀ e, Injective (arc e))
    (hvertex : ∀ e t v, arc e t = pos v →
      (t = 0 ∧ (ends e).1 = v) ∨ (t = 1 ∧ (ends e).2 = v))
    (hcross : ∀ e f, e ≠ f → ∀ t s, arc e t = arc f s → ∃ v, arc e t = pos v) :
    ∃ B : V → Set GridPoint, ∃ C : E → Set GridPoint,
      (∀ v, (B v).Finite ∧ (grid.induce (B v)).Connected) ∧
      (∀ e, (C e).Finite ∧ (grid.induce (C e)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ v e, v ≠ (ends e).1 → v ≠ (ends e).2 → Disjoint (B v) (C e)) ∧
      (∀ e, (B (ends e).1 ∩ C e).Nonempty ∧ (B (ends e).2 ∩ C e).Nonempty) := by
  have tip_vertex (e : E) (i : Bool) (t : unitInterval) (v : V)
      (ht : t ∈ (if i then Icc rightCut 1 else Icc 0 leftCut)) (hx : arc e t = pos v) :
      vertexAt ends e i = v := by
    rcases hvertex e t v hx with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · cases i
      · exact hv
      · exact (not_le_of_gt (cut_bounds.1.trans cut_bounds.2.1) ht.1).elim
    · cases i
      · exact (not_le_of_gt (cut_bounds.2.1.trans cut_bounds.2.2) ht.2).elim
      · exact hv
  have mid_no_vertex (e : E) (t : unitInterval) (v : V) (ht : t ∈ Icc leftCut rightCut) :
      arc e t ≠ pos v := by
    intro hx
    rcases hvertex e t v hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (not_le_of_gt cut_bounds.1) ht.1
    · exact (not_le_of_gt cut_bounds.2.2) ht.2
  let K := Sum.elim (star ends pos arc) (middle ends pos arc)
  have facts (i : V ⊕ E) : IsCompact (K i) ∧ IsConnected (K i) := by
    cases i
    · exact star_compact_connected ends pos arc _
    · exact middle_compact_connected ends pos arc _
  obtain ⟨S, hS, hsep⟩ := exists_grid_representation K (fun i => (facts i).1) (fun i => (facts i).2)
  refine ⟨fun v => S (.inl v), fun e => S (.inr e), fun v => hS _, fun e => hS _, ?_, ?_, ?_, ?_⟩
  · intro v w hvw
    apply (hsep (.inl v) (.inl w)).mpr
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases star_cases ends pos arc hx with rfl | ⟨e, i, t, hvi, ht, ht'⟩ <;>
      rcases star_cases ends pos arc hy with hy | ⟨f, j, s, hwj, hs, hs'⟩
    · exact hvw (hpos hy)
    · exact hvw ((tip_vertex f j s v hs hs').symm.trans hwj)
    · exact hvw (hvi.symm.trans (tip_vertex e i t w ht (ht'.trans hy)))
    · by_cases hef : e = f
      · subst f
        cases i <;> cases j
        · exact hvw (hvi.symm.trans hwj)
        · have e_ts := harc e (ht'.trans hs'.symm)
          subst s
          exact (not_le_of_gt cut_bounds.2.1) (hs.1.trans ht.2)
        · have e_ts := harc e (ht'.trans hs'.symm)
          subst s
          exact (not_le_of_gt cut_bounds.2.1) (ht.1.trans hs.2)
        · exact hvw (hvi.symm.trans hwj)
      · obtain ⟨u, hu⟩ := hcross e f hef t s (ht'.trans hs'.symm)
        exact hvw (hvi.symm.trans ((tip_vertex e i t u ht hu).trans
          ((tip_vertex f j s u hs (hs'.trans (ht'.symm.trans hu))).symm.trans hwj)))
  · intro e f hef
    apply (hsep (.inr e) (.inr f)).mpr
    apply Set.disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
    obtain ⟨v, hv⟩ := hcross e f hef t s heq.symm
    exact mid_no_vertex e t v ht hv
  · intro v e hv₁ hv₂
    apply (hsep (.inl v) (.inr e)).mpr
    apply Set.disjoint_left.mpr
    rintro x hx ⟨s, hs, rfl⟩
    rcases star_cases ends pos arc hx with hx | ⟨f, i, t, hvi, ht, ht'⟩
    · exact mid_no_vertex e s v hs hx
    · by_cases hef : e = f
      · subst f
        cases i
        · exact hv₁ hvi.symm
        · exact hv₂ hvi.symm
      · obtain ⟨u, hu⟩ := hcross e f hef s t ht'.symm
        exact mid_no_vertex e s u hs hu
  · intro e
    have transfer (i : Bool) : (S (.inl (vertexAt ends e i)) ∩ S (.inr e)).Nonempty := by
      rw [← Set.not_disjoint_iff_nonempty_inter,
        hsep (.inl (vertexAt ends e i)) (.inr e), Set.not_disjoint_iff_nonempty_inter]
      exact tip_contains_at_cut ends pos arc e i
    exact ⟨transfer false, transfer true⟩

end ArcGridModel

#print axioms ArcGridModel.exists_grid_model
end

end

-- ConnectorPath
section

namespace ConnectorPath

variable {V : Type*} {G : SimpleGraph V}

/-- A reachable pair of sets admits a connecting path whose only contacts
with the two sets are its endpoints. Apply this inside a connector region. -/
theorem exists_trimmed_path {A B : Set V} {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hr : G.Reachable x y) :
    ∃ (a b : V) (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.IsPath ∧
      (∀ z ∈ p.support, z ∈ A → z = a) ∧ (∀ z ∈ p.support, z ∈ B → z = b) := by
  classical
  let P (n : ℕ) := ∃ (a b : V) (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨p⟩ := hr
    exact ⟨p.length, x, y, p, hx, hy, rfl⟩
  obtain ⟨a, b, p, ha, hb, hp⟩ := Nat.find_spec hex
  have left (z : V) (hz : z ∈ p.support) (hzA : z ∈ A) : z = a := by
    by_contra hne
    have hl := Nat.find_min' hex ⟨z, b, p.dropUntil z hz, hzA, hb, rfl⟩
    have he := congrArg SimpleGraph.Walk.length (p.take_spec hz)
    rw [SimpleGraph.Walk.length_append, hp] at he
    have hn : (p.takeUntil z hz).length ≠ 0 :=
      fun h => hne (SimpleGraph.Walk.eq_of_length_eq_zero h).symm
    omega
  have right (z : V) (hz : z ∈ p.support) (hzB : z ∈ B) : z = b := by
    by_contra hne
    have hl := Nat.find_min' hex ⟨a, z, p.takeUntil z hz, ha, hzB, rfl⟩
    have he := congrArg SimpleGraph.Walk.length (p.take_spec hz)
    rw [SimpleGraph.Walk.length_append, hp] at he
    have hn : (p.dropUntil z hz).length ≠ 0 :=
      fun h => hne (SimpleGraph.Walk.eq_of_length_eq_zero h)
    omega
  exact ⟨a, b, p.toPath, ha, hb, p.toPath.isPath,
    fun z hz => left z (p.support_toPath_subset_support hz),
    fun z hz => right z (p.support_toPath_subset_support hz)⟩

end ConnectorPath

#print axioms ConnectorPath.exists_trimmed_path

end

-- GridBranchSets
section

noncomputable section

namespace GridBranchSets

open Set SimpleGraph Function

variable {W V E : Type*} [Finite E]

/-- Convert disjoint vertex regions and edge connectors into disjoint finite
connected branch sets, recording an actual host edge for every modeled edge. -/
theorem exists_branch_sets (G : SimpleGraph W) (ends : E → V × V)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (B : V → Set W) (C : E → Set W)
    (hB : ∀ v, (B v).Finite ∧ (G.induce (B v)).Connected)
    (hC : ∀ e, (C e).Finite ∧ (G.induce (C e)).Connected)
    (hBB : ∀ v w, v ≠ w → Disjoint (B v) (B w))
    (hCC : ∀ e f, e ≠ f → Disjoint (C e) (C f))
    (hBC : ∀ v e, v ≠ (ends e).1 → v ≠ (ends e).2 → Disjoint (B v) (C e))
    (hmeet : ∀ e, (B (ends e).1 ∩ C e).Nonempty ∧ (B (ends e).2 ∩ C e).Nonempty) :
    ∃ S : V → Set W, (∀ v, (S v).Finite ∧ (G.induce (S v)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (S v) (S w)) ∧
      ∃ (first last : E → W), (∀ e, first e ∈ S (ends e).1 ∧ last e ∈ S (ends e).2 ∧
        G.Adj (first e) (last e)) ∧ Injective (fun e => s(first e, last e)) := by
  classical
  have one (e : E) : ∃ (a b : C e) (p : (G.induce (C e)).Walk a b),
      a.val ∈ B (ends e).1 ∧ b.val ∈ B (ends e).2 ∧ p.IsPath ∧
      ∀ z ∈ p.support, z.val ∈ B (ends e).2 → z = b := by
    obtain ⟨x, hxB, hxC⟩ := (hmeet e).1
    obtain ⟨y, hyB, hyC⟩ := (hmeet e).2
    exact (ConnectorPath.exists_trimmed_path (G := G.induce (C e))
      (A := Subtype.val ⁻¹' B (ends e).1) (B := Subtype.val ⁻¹' B (ends e).2)
      (x := ⟨x, hxC⟩) (y := ⟨y, hyC⟩) hxB hyB ((hC e).2 _ _)).imp fun _ h =>
        h.imp fun _ h => h.imp fun _ ⟨ha, hb, hp, _, hlast⟩ => ⟨ha, hb, hp, hlast⟩
  choose a b p ha hb hp hlast using one
  have pnonempty (e : E) : ¬ (p e).Nil := fun hn =>
    Set.disjoint_left.mp (hBB _ _ (hne e)) (ha e)
      ((congrArg Subtype.val hn.eq).symm ▸ hb e)
  let U (e : E) : Set W := {x | ∃ z ∈ (p e).dropLast.support, z.val = x}
  have intoC (e : E) : U e ⊆ C e := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have Ufinite (e : E) : (U e).Finite := (hC e).1.subset (intoC e)
  have Uconnected (e : E) : (G.induce (U e)).Connected := by
    let q := (p e).dropLast.map (SimpleGraph.Embedding.induce (C e)).toHom
    have he : U e = {x | x ∈ q.support} := by
      ext x
      change (∃ z ∈ (p e).dropLast.support, z.val = x) ↔ x ∈ q.support
      rw [Walk.support_map, List.mem_map]
      rfl
    rw [he]
    exact q.connected_induce_support
  have first_mem (e : E) : (a e).val ∈ U e := ⟨a e, (p e).dropLast.start_mem_support, rfl⟩
  have last_disjoint (e : E) : Disjoint (U e) (B (ends e).2) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hzB
    have hs := (p e).support_dropLast_concat (pnonempty e)
    have hz' : z ∈ (p e).support := hs ▸ List.mem_append_left _ hz
    obtain rfl := hlast e z hz' hzB
    have hnodup := (hp e).support_nodup
    rw [← hs] at hnodup
    exact List.disjoint_of_nodup_append hnodup hz (by simp)
  let S (v : V) := B v ∪ ⋃ e : {e : E // (ends e).1 = v}, U e
  have hsub (v : V) : B v ⊆ S v := Set.subset_union_left
  have hinclude (e : E) : U e ⊆ S (ends e).1 := fun _ hx =>
    Or.inr (mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)
  have hcontract (v : V) : (G.induce (S v)).Connected := by
    obtain ⟨r, hr⟩ := (hB v).2.nonempty
    apply G.induce_connected_of_patches r (hsub v hr)
    intro x hx
    rcases hx with hx | hx
    · exact ⟨B v, hsub v, hr, hx, (hB v).2 _ _⟩
    · obtain ⟨⟨e, he⟩, hx⟩ := mem_iUnion.mp hx
      have haa : (a e).val ∈ B v := he ▸ ha e
      let T := B v ∪ U e
      have hbT : r ∈ T := Or.inl hr
      have hxT : x ∈ T := Or.inr hx
      have hconn := G.induce_union_connected (hB v).2.preconnected (Uconnected e).preconnected
        ⟨(a e).val, haa, first_mem e⟩
      refine ⟨T, Set.union_subset (hsub v) ?_, hbT, hxT, hconn _ _⟩
      exact he ▸ hinclude e
  have Udisjoint {v : V} {e : E} (h : (ends e).1 ≠ v) : Disjoint (U e) (B v) := by
    by_cases h' : (ends e).2 = v
    · rw [← h']
      exact last_disjoint e
    · exact ((hBC v e h.symm (Ne.symm h')).symm).mono_left (intoC e)
  have Sdisjoint (v w : V) (hvw : v ≠ w) : Disjoint (S v) (S w) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp (hBB v w hvw) hx hy
    · obtain ⟨⟨f, hf⟩, hy⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (Udisjoint (hf.trans_ne hvw.symm)) hy hx
    · obtain ⟨⟨e, he⟩, hx⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (Udisjoint (he.trans_ne hvw)) hx hy
    · obtain ⟨⟨e, he⟩, hx⟩ := mem_iUnion.mp hx
      obtain ⟨⟨f, hf⟩, hy⟩ := mem_iUnion.mp hy
      have hef : e ≠ f := fun h => hvw (he.symm.trans (h ▸ hf))
      exact Set.disjoint_left.mp (hCC e f hef) (intoC e hx) (intoC f hy)
  let first (e : E) := (p e).penultimate.val
  let last (e : E) := (b e).val
  have firstU (e : E) : first e ∈ U e := ⟨_, (p e).dropLast.end_mem_support, rfl⟩
  refine ⟨S, fun v => ⟨(hB v).1.union (finite_iUnion fun e => Ufinite e.val), hcontract v⟩,
    Sdisjoint, first, last, fun e => ⟨hinclude e (firstU e), hsub _ (hb e), (p e).adj_penultimate (pnonempty e)⟩, ?_⟩
  intro e f hef
  change s(first e, last e) = s(first f, last f) at hef
  by_contra hn
  have hc := Set.disjoint_left.mp (hCC e f hn) (intoC e (firstU e))
  rcases (Sym2.mk_eq_mk_iff (p := (first e, last e)) (q := (first f, last f))).mp hef with h | h
  · have heq : first e = first f := congrArg Prod.fst h
    exact hc (heq.symm ▸ intoC f (firstU f))
  · have heq : first e = last f := congrArg Prod.fst h
    exact hc (heq.symm ▸ (b f).property)

end GridBranchSets

#print axioms GridBranchSets.exists_branch_sets
end

end

-- SparseCycleBasis
section

noncomputable section

open scoped BigOperators

namespace SparseCycleBasis

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- Unoriented incidence over the field with two elements. -/
def boundary (ends : E → V × V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  ∑ e, (LinearMap.proj e).smulRight (Pi.single (ends e).1 1 + Pi.single (ends e).2 1)

private theorem boundary_apply (ends : E → V × V) (x : E → ZMod 2) (v : V) :
    boundary ends x v = ∑ e, x e * ((if (ends e).1 = v then 1 else 0) +
      (if (ends e).2 = v then 1 else 0)) := by
  simp [boundary, LinearMap.sum_apply, Pi.single_apply, Finset.sum_apply, eq_comm]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp [mul_add]

/-- The boundary of an edge-coordinate vector is the sum of its endpoints. -/
theorem boundary_single [DecidableEq E] (ends : E → V × V) (e : E) :
    boundary ends (Pi.single e 1) = Pi.single (ends e).1 1 + Pi.single (ends e).2 1 := by
  ext v
  rw [boundary_apply, Finset.sum_eq_single e]
  · simp [Pi.single_apply, eq_comm]
  · intro j _ hj
    simp [hj]
  · simp

/-- Relabeling the vertices by an injection leaves the edge-coordinate
cycle space unchanged, including when there are extra isolated vertices. -/
theorem ker_boundary_relabel {W : Type*} [DecidableEq W]
    (ends : E → V × V) (label : V → W) (hinj : Function.Injective label) :
    (boundary (fun e => (label (ends e).1, label (ends e).2))).ker = (boundary ends).ker := by
  have on_image (x : E → ZMod 2) (v : V) :
      boundary (fun e => (label (ends e).1, label (ends e).2)) x (label v) =
        boundary ends x v := by
    rw [boundary_apply, boundary_apply]
    simp only [hinj.eq_iff]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hx
    funext v
    rw [← on_image, hx]
    rfl
  · intro hx
    funext w
    by_cases hw : w ∈ Set.range label
    · obtain ⟨v, rfl⟩ := hw
      rw [on_image, hx]
      rfl
    · rw [boundary_apply]
      have hne (v : V) : label v ≠ w := fun h => hw ⟨v, h⟩
      simp [hne]

theorem exists_other_at (ends : E → V × V) {x : E → ZMod 2}
    (hx : x ∈ (boundary ends).ker) (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    {e : E} (he : x e ≠ 0) {v : V} (hv : (ends e).1 = v ∨ (ends e).2 = v) :
    ∃ f, f ≠ e ∧ x f ≠ 0 ∧ ((ends f).1 = v ∨ (ends f).2 = v) := by
  classical
  by_contra! h
  have hzero : boundary ends x v = 0 := congrFun (LinearMap.mem_ker.mp hx) v
  rw [boundary_apply, Finset.sum_eq_single e] at hzero
  · rcases hv with hi | hi
    · have hnot : (ends e).2 ≠ v := fun h' => hloop e (hi.trans h'.symm)
      exact he (by simpa [hi, hnot] using hzero)
    · have hnot : (ends e).1 ≠ v := fun h' => hloop e (h'.trans hi.symm)
      exact he (by simpa [hi, hnot] using hzero)
  · intro f _ hfe
    by_cases hfx : x f = 0
    · simp [hfx]
    · have hnot := h f hfe hfx
      simp [hnot.1, hnot.2]
  · simp

/-- A nonzero binary cycle on a simple graph occupies at least three edges. -/
theorem three_le_support_card (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hparallel : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    (x : (boundary ends).ker) (hx : x ≠ 0) :
    3 ≤ (Finset.univ.filter fun e => x.val e ≠ 0).card := by
  classical
  have hex : ∃ e, x.val e ≠ 0 := by
    by_contra! h
    exact hx (Subtype.ext (funext h))
  obtain ⟨e, he⟩ := hex
  obtain ⟨f, hfe, hf, hfinc⟩ := exists_other_at ends x.property hloop he
    (v := (ends e).1) (Or.inl rfl)
  obtain ⟨g, hge, hg, hginc⟩ := exists_other_at ends x.property hloop he
    (v := (ends e).2) (Or.inr rfl)
  have hfg : f ≠ g := by
    intro heq
    subst g
    apply hfe
    apply hparallel
    rcases hfinc with h₁ | h₁ <;> rcases hginc with h₂ | h₂
    · exact (hloop e (h₁.symm.trans h₂)).elim
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₂ h₁)
    · exact (hloop e (h₁.symm.trans h₂)).elim
  have hsub : ({e, f, g} : Finset E) ⊆ Finset.univ.filter (fun i => x.val i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [he]
    · simp [hf]
    · simp [hg]
  simpa [Finset.card_insert_of_notMem, hfe.symm, hge.symm, hfg] using Finset.card_le_card hsub

/-- A binary cycle-space generating family in which each edge occurs at most
twice gives the linear edge bound. No plane embedding is needed for this step. -/
theorem edge_card_le_three_mul [Fintype V] (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hparallel : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    {I : Type*} [Fintype I] (cycles : I → (boundary ends).ker)
    (hspan : Submodule.span (ZMod 2) (Set.range cycles) = ⊤)
    (hnz : ∀ i, cycles i ≠ 0)
    (hsparse : ∀ e, (Finset.univ.filter fun i => (cycles i).val e ≠ 0).card ≤ 2) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  have hdim := finrank_range_le_card (R := ZMod 2) cycles
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cycles)) ≤ _ at hdim
  rw [hspan, finrank_top] at hdim
  have hrank := (boundary ends).finrank_range_add_finrank_ker
  have hrange := Submodule.finrank_le (boundary ends).range
  rw [Module.finrank_pi] at hrange hrank
  have hlower : 3 * Fintype.card I ≤
      ∑ i, (Finset.univ.filter fun e => (cycles i).val e ≠ 0).card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum
      (s := (Finset.univ : Finset I)) (fun i _ => three_le_support_card ends hloop hparallel
        (cycles i) (hnz i))
  have hswap :
      (∑ i, (Finset.univ.filter fun e => (cycles i).val e ≠ 0).card) =
        ∑ e, (Finset.univ.filter fun i => (cycles i).val e ≠ 0).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hupper : (∑ e, (Finset.univ.filter fun i => (cycles i).val e ≠ 0).card) ≤
      2 * Fintype.card E := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum
      (s := (Finset.univ : Finset E)) (fun e _ => hsparse e)
  omega

end SparseCycleBasis

#print axioms SparseCycleBasis.edge_card_le_three_mul
end

end

-- SparseCycleDeletion
section

noncomputable section

namespace SparseCycleDeletion

variable {M I J : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype I]

def support (g : I → M) (φ : M →ₗ[ZMod 2] ZMod 2) : Finset I := by
  classical
  exact Finset.univ.filter fun i => φ (g i) ≠ 0

private theorem mem_support {g : I → M} {φ : M →ₗ[ZMod 2] ZMod 2} {i : I} :
    i ∈ support g φ ↔ φ (g i) ≠ 0 := by
  classical
  simp [support]

/-- Intersecting the span with the kernel of one coordinate preserves the
property that every retained coordinate sees at most two generators. -/
theorem exists_generators_after_delete (g : I → M) (φ : M →ₗ[ZMod 2] ZMod 2)
    (ψ : J → M →ₗ[ZMod 2] ZMod 2)
    (hφ : (support g φ).card ≤ 2) (hψ : ∀ j, (support g (ψ j)).card ≤ 2) :
    ∃ d : I → M, Submodule.span (ZMod 2) (Set.range d) =
      Submodule.span (ZMod 2) (Set.range g) ⊓ φ.ker ∧
      ∀ j, (support d (ψ j)).card ≤ 2 := by
  classical
  by_cases hn : (support g φ).Nonempty
  · obtain ⟨p, hp⟩ := hn
    have hp' : φ (g p) = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (mem_support.mp hp)
    let proj : M →ₗ[ZMod 2] M := LinearMap.id - φ.smulRight (g p)
    let d (i : I) := proj (g i)
    have heval (x : M) : proj x = x - φ x • g p := rfl
    have hdp : d p = 0 := by simp [d, heval, hp']
    refine ⟨d, ?_, ?_⟩
    · have hmap : Submodule.span (ZMod 2) (Set.range d) =
          (Submodule.span (ZMod 2) (Set.range g)).map proj := by
        rw [Submodule.map_span]
        congr 1
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨g i, ⟨i, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
      rw [hmap]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
        · rw [heval]
          exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_range_self p)))
        · simp [heval, hp']
      · intro hx
        refine ⟨x, hx.1, ?_⟩
        simp [heval, LinearMap.mem_ker.mp hx.2]
    · intro j
      let S := support g (ψ j)
      let T := support d (ψ j)
      have hpT : p ∉ T := by simp [T, mem_support, hdp]
      have extra {i : I} (hiT : i ∈ T) (hiS : i ∉ S) :
          p ∈ S ∧ i ∈ (support g φ).erase p := by
        have hi : ψ j (g i) = 0 := by simpa [S, mem_support] using hiS
        have hi' : ψ j (d i) ≠ 0 := mem_support.mp hiT
        refine ⟨mem_support.mpr ?_, Finset.mem_erase.mpr ⟨?_, mem_support.mpr ?_⟩⟩
        · intro hz
          exact hi' (by simp [d, heval, hi, hz])
        · exact fun he => hpT (he ▸ hiT)
        · intro hz
          exact hi' (by simp [d, heval, hi, hz])
      by_cases hex : ∃ q ∈ T, q ∉ S
      · obtain ⟨q, hqT, hqS⟩ := hex
        obtain ⟨hpS, hqφ⟩ := extra hqT hqS
        have hφ' : ((support g φ).erase p).card ≤ 1 := by
          rw [Finset.card_erase_of_mem hp]
          omega
        have hsub : T ⊆ insert q (S.erase p) := by
          intro i hiT
          by_cases hiS : i ∈ S
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hpT (h ▸ hiT), hiS⟩)
          · exact Finset.mem_insert.mpr (Or.inl (Finset.card_le_one.mp hφ' i (extra hiT hiS).2 q hqφ))
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        rw [Finset.card_erase_of_mem hpS] at hcard
        exact hcard.trans (by have := hψ j; change S.card ≤ 2 at this; omega)
      · exact (Finset.card_le_card (fun i hi => by by_contra hnS; exact hex ⟨i, hi, hnS⟩)).trans (hψ j)
  · refine ⟨g, ?_, hψ⟩
    apply le_antisymm ?_ inf_le_left
    refine le_inf le_rfl (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hi
    exact hn ⟨i, mem_support.mpr hi⟩

/-- Delete any finite set of coordinates while retaining the two-generator
bound uniformly over the original coordinate family. -/
theorem exists_generators_after_delete_finset (g : I → M) (ψ : J → M →ₗ[ZMod 2] ZMod 2)
    (hψ : ∀ j, (support g (ψ j)).card ≤ 2) (D : Finset J) :
    ∃ d : I → M, Submodule.span (ZMod 2) (Set.range d) =
      Submodule.span (ZMod 2) (Set.range g) ⊓ (⨅ j ∈ D, (ψ j).ker) ∧
      ∀ j, (support d (ψ j)).card ≤ 2 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨g, by simp, hψ⟩
  | @insert j D hj ih =>
    obtain ⟨d, hd, hs⟩ := ih
    obtain ⟨e, he, ht⟩ := exists_generators_after_delete d (ψ j) ψ (hs j) hs
    refine ⟨e, ?_, ht⟩
    rw [he, hd]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hx, hD⟩, h⟩
      exact ⟨hx, fun i hi => hi.elim (fun h' => h' ▸ h) (hD i)⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx, fun i hi => h i (Or.inr hi)⟩, h j (Or.inl rfl)⟩

end SparseCycleDeletion

#print axioms SparseCycleDeletion.exists_generators_after_delete

#print axioms SparseCycleDeletion.exists_generators_after_delete_finset
end

end

-- SparseEdgeBound
section

noncomputable section

namespace SparseEdgeBound

/-- The sparse cycle argument also permits zero vectors. These can arise
when generators are projected after edge deletion or contraction. -/
theorem edge_card_le_three_mul {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
    (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hparallel : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    (cycles : I → (SparseCycleBasis.boundary ends).ker)
    (hspan : Submodule.span (ZMod 2) (Set.range cycles) = ⊤)
    (hsparse : ∀ e, (Finset.univ.filter fun i => (cycles i).val e ≠ 0).card ≤ 2) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  let J := {i : I // cycles i ≠ 0}
  let nz (j : J) := cycles j.val
  refine SparseCycleBasis.edge_card_le_three_mul ends hloop hparallel nz ?_ (fun j => j.property) ?_
  · rw [← hspan]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      exact Submodule.subset_span (Set.mem_range_self j.val)
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      by_cases h : cycles i = 0
      · rw [h]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span (Set.mem_range_self (⟨i, h⟩ : J))
  · intro e
    apply le_trans (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (hsparse e)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

/-- Use a spanning family presented in the ambient edge-coordinate space. -/
theorem edge_card_le_three_mul_of_ambient {V E I : Type*} [Fintype V] [Fintype E]
    [Fintype I] [DecidableEq V] (ends : E → V × V)
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hparallel : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    (cycles : I → E → ZMod 2)
    (hspan : Submodule.span (ZMod 2) (Set.range cycles) = (SparseCycleBasis.boundary ends).ker)
    (hsparse : ∀ e, (Finset.univ.filter fun i => cycles i e ≠ 0).card ≤ 2) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let K := (SparseCycleBasis.boundary ends).ker
  let g (i : I) : K := ⟨cycles i, by
    change cycles i ∈ (SparseCycleBasis.boundary ends).ker
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  refine edge_card_le_three_mul ends hloop hparallel g ?_ hsparse
  apply le_antisymm le_top
  intro x _
  have he : Submodule.span (ZMod 2) (Set.range cycles) =
      (Submodule.span (ZMod 2) (Set.range g)).map K.subtype := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨g i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hx : x.val ∈ (Submodule.span (ZMod 2) (Set.range g)).map K.subtype := by
    rw [← he, hspan]
    exact x.property
  obtain ⟨y, hy, heq⟩ := hx
  exact Subtype.ext heq ▸ hy

end SparseEdgeBound

#print axioms SparseEdgeBound.edge_card_le_three_mul

#print axioms SparseEdgeBound.edge_card_le_three_mul_of_ambient
end

end

-- RectGridCycles
section

noncomputable section

namespace RectGridCycles

open Function

abbrev Vertex (a b : ℕ) := Fin (a + 1) × Fin (b + 1)
abbrev Edge (a b : ℕ) := (Fin a × Fin (b + 1)) ⊕ (Fin (a + 1) × Fin b)
abbrev Face (a b : ℕ) := Fin a × Fin b

variable {a b : ℕ}

def ends : Edge a b → Vertex a b × Vertex a b
  | .inl (i, j) => ((i.castSucc, j), (i.succ, j))
  | .inr (i, j) => ((i, j.castSucc), (i, j.succ))

private def bottom (f : Face a b) : Edge a b := .inl (f.1, f.2.castSucc)
private def top (f : Face a b) : Edge a b := .inl (f.1, f.2.succ)
private def left (f : Face a b) : Edge a b := .inr (f.1.castSucc, f.2)
private def right (f : Face a b) : Edge a b := .inr (f.1.succ, f.2)

/-- The four edge coordinates around a single square. -/
def square (f : Face a b) : Edge a b → ZMod 2 :=
  Pi.single (bottom f) 1 + Pi.single (top f) 1 + Pi.single (left f) 1 + Pi.single (right f) 1

/-- Every square has zero boundary over the binary field. -/
theorem square_mem_cycle (f : Face a b) : square f ∈ (SparseCycleBasis.boundary ends).ker := by
  apply LinearMap.mem_ker.mpr
  simp only [square, map_add, SparseCycleBasis.boundary_single]
  ext v
  simp only [bottom, top, left, right, ends, Pi.add_apply, Pi.zero_apply]
  let coord (w : Vertex a b) : Vertex a b → ZMod 2 := Pi.single w 1
  let A := coord (f.1.castSucc, f.2.castSucc) v
  let B := coord (f.1.succ, f.2.castSucc) v
  let C := coord (f.1.castSucc, f.2.succ) v
  let D := coord (f.1.succ, f.2.succ) v
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  change (A + B) + (C + D) + (A + C) + (B + D) = 0
  calc
    (A + B) + (C + D) + (A + C) + (B + D) =
        (A + A) + (B + B) + (C + C) + (D + D) := by abel
    _ = 0 := by simp [hz]

private theorem card_filter_two_injections {I J : Type*} [Fintype I] [DecidableEq J]
    (f g : I → J) (hf : Injective f) (hg : Injective g) (j : J) :
    (Finset.univ.filter fun i => f i = j ∨ g i = j).card ≤ 2 := by
  classical
  rw [Finset.filter_or]
  apply (Finset.card_union_le _ _).trans
  have card_le (h : I → J) (hinj : Injective h) :
      (Finset.univ.filter fun i => h i = j).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact hinj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  exact Nat.add_le_add (card_le f hf) (card_le g hg)

private theorem bottom_injective : Injective (bottom (a := a) (b := b)) := by
  intro x y he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Sum.inl.inj he)
  exact Prod.ext h₁ (Fin.castSucc_injective _ h₂)

private theorem top_injective : Injective (top (a := a) (b := b)) := by
  intro x y he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Sum.inl.inj he)
  exact Prod.ext h₁ (Fin.succ_injective _ h₂)

private theorem left_injective : Injective (left (a := a) (b := b)) := by
  intro x y he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Sum.inr.inj he)
  exact Prod.ext (Fin.castSucc_injective _ h₁) h₂

private theorem right_injective : Injective (right (a := a) (b := b)) := by
  intro x y he
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp (Sum.inr.inj he)
  exact Prod.ext (Fin.succ_injective _ h₁) h₂

/-- A horizontal or vertical grid edge appears in at most two square boundaries. -/
theorem square_family_sparse (e : Edge a b) :
    (Finset.univ.filter fun f => square f e ≠ 0).card ≤ 2 := by
  cases e with
  | inl e =>
    refine (Finset.card_le_card ?_).trans
      (card_filter_two_injections bottom top bottom_injective top_injective (.inl e))
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    by_contra! h
    apply hf
    have hb : (Sum.inl e : Edge a b) ≠ bottom f := Ne.symm h.1
    have ht : (Sum.inl e : Edge a b) ≠ top f := Ne.symm h.2
    simp [square, hb, ht, left, right]
  | inr e =>
    refine (Finset.card_le_card ?_).trans
      (card_filter_two_injections left right left_injective right_injective (.inr e))
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    by_contra! h
    apply hf
    have hl : (Sum.inr e : Edge a b) ≠ left f := Ne.symm h.1
    have hr : (Sum.inr e : Edge a b) ≠ right f := Ne.symm h.2
    simp [square, hl, hr, bottom, top]

private theorem no_loops (e : Edge a b) : (ends e).1 ≠ (ends e).2 := by
  cases e with
  | inl e =>
    intro h
    have he := congrArg (fun v : Vertex a b => v.1.val) h
    change e.1.val = e.1.val + 1 at he
    omega
  | inr e =>
    intro h
    have he := congrArg (fun v : Vertex a b => v.2.val) h
    change e.2.val = e.2.val + 1 at he
    omega

private theorem horizontal_vertex {e : Fin a × Fin (b + 1)} {v : Vertex a b}
    (h : (ends (.inl e)).1 = v ∨ (ends (.inl e)).2 = v) :
    e.2 = v.2 ∧ (e.1.val = v.1.val ∨ e.1.val + 1 = v.1.val) := by
  rcases h with h | h
  · exact ⟨congrArg Prod.snd h, Or.inl (congrArg (fun w : Vertex a b => w.1.val) h)⟩
  · exact ⟨congrArg Prod.snd h, Or.inr (congrArg (fun w : Vertex a b => w.1.val) h)⟩

private theorem vertical_vertex {e : Fin (a + 1) × Fin b} {v : Vertex a b}
    (h : (ends (.inr e)).1 = v ∨ (ends (.inr e)).2 = v) :
    e.1 = v.1 ∧ (e.2.val = v.2.val ∨ e.2.val + 1 = v.2.val) := by
  rcases h with h | h
  · exact ⟨congrArg Prod.fst h, Or.inl (congrArg (fun w : Vertex a b => w.2.val) h)⟩
  · exact ⟨congrArg Prod.fst h, Or.inr (congrArg (fun w : Vertex a b => w.2.val) h)⟩

/-- The subgraph with only vertical edges and the bottom row is a comb.
A cycle confined to this subgraph is zero. -/
theorem cycle_zero_of_horizontal_above_bottom_zero {x : Edge a b → ZMod 2}
    (hx : x ∈ (SparseCycleBasis.boundary ends).ker)
    (hrow : ∀ i j, 0 < (j : Fin (b + 1)).val → x (.inl (i, j)) = 0) : x = 0 := by
  classical
  have hvertical (e : Fin (a + 1) × Fin b) : x (.inr e) = 0 := by
    by_contra he
    let used := (Finset.univ : Finset (Fin (a + 1) × Fin b)).filter (fun f => x (.inr f) ≠ 0)
    have he' : e ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image used (fun f => f.2.val) ⟨e, he'⟩
    have hfx := (Finset.mem_filter.mp hf).2
    let v : Vertex a b := (f.1, f.2.succ)
    obtain ⟨g, hgf, hg, hgv⟩ := SparseCycleBasis.exists_other_at ends hx no_loops hfx
      (v := v) (Or.inr rfl)
    cases g with
    | inl g =>
      have hr := congrArg Fin.val (horizontal_vertex hgv).1
      change g.2.val = f.2.val + 1 at hr
      exact hg (hrow g.1 g.2 (by omega))
    | inr g =>
      obtain ⟨hg₁, hg₂ | hg₂⟩ := vertical_vertex hgv
      · have hm := hmax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
        change g.2.val = f.2.val + 1 at hg₂
        omega
      · apply hgf
        apply congrArg Sum.inr
        exact Prod.ext hg₁ (Fin.ext (by change g.2.val + 1 = f.2.val + 1 at hg₂; omega))
  ext e
  cases e with
  | inr e => exact hvertical e
  | inl e =>
    by_contra he
    let used := (Finset.univ : Finset (Fin a × Fin (b + 1))).filter (fun f => x (.inl f) ≠ 0)
    have he' : e ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image used (fun f => f.1.val) ⟨e, he'⟩
    have hfx := (Finset.mem_filter.mp hf).2
    let v : Vertex a b := (f.1.succ, f.2)
    obtain ⟨g, hgf, hg, hgv⟩ := SparseCycleBasis.exists_other_at ends hx no_loops hfx
      (v := v) (Or.inr rfl)
    cases g with
    | inl g =>
      obtain ⟨hg₂, hg₁ | hg₁⟩ := horizontal_vertex hgv
      · have hm := hmax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
        change g.1.val = f.1.val + 1 at hg₁
        omega
      · apply hgf
        apply congrArg Sum.inl
        exact Prod.ext (Fin.ext (by change g.1.val + 1 = f.1.val + 1 at hg₁; omega)) hg₂
    | inr g => exact hg (hvertical g)

private abbrev Horizontal (a b : ℕ) := Fin a × Fin (b + 1)

private def hWeight (x : Edge a b → ZMod 2) (e : Horizontal a b) : ℕ :=
  if x (.inl e) = 0 then 0 else e.2.val

private def measure (x : Edge a b → ZMod 2) : ℕ := ∑ e, hWeight x e

private theorem weight_square_lt (x : Edge a b → ZMod 2) (f : Face a b)
    (hx : x (top f) ≠ 0) : measure (x + square f) < measure x := by
  classical
  let bot : Horizontal a b := (f.1, f.2.castSucc)
  let up : Horizontal a b := (f.1, f.2.succ)
  have hd : bot ≠ up := fun h => by
    have hv := congrArg (fun e : Horizontal a b => e.2.val) h
    change f.2.val = f.2.val + 1 at hv
    omega
  let rem := (Finset.univ : Finset (Horizontal a b)).erase up
  have hbot : bot ∈ rem := Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩
  have he (y : Edge a b → ZMod 2) : measure y =
      (∑ e ∈ rem.erase bot, hWeight y e) + hWeight y bot + hWeight y up := by
    rw [measure, Finset.sum_erase_add _ _ hbot,
      Finset.sum_erase_add _ _ (Finset.mem_univ up)]
  have hsame : (∑ e ∈ rem.erase bot, hWeight (x + square f) e) =
      ∑ e ∈ rem.erase bot, hWeight x e := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨h₁, h₂⟩ := Finset.mem_erase.mp he
    have h₃ := (Finset.mem_erase.mp h₂).1
    have hs : square f (.inl e) = 0 := by
      change e ≠ (f.1, f.2.castSucc) at h₁
      change e ≠ (f.1, f.2.succ) at h₃
      simp [square, bottom, top, left, right, h₁, h₃]
    simp [hWeight, hs]
  have htop : square f (top f) = 1 := by
    have h : f.2.succ ≠ f.2.castSucc := fun he => hd (Prod.ext rfl he.symm)
    simp [square, top, bottom, left, right, h]
  have hzero : (x + square f) (top f) = 0 := by
    have h1 : x (top f) = 1 := (by decide : ∀ v : ZMod 2, v ≠ 0 → v = 1) _ hx
    rw [Pi.add_apply, htop, h1]
    decide
  have hup : hWeight (x + square f) up = 0 := by
    change (if (x + square f) (top f) = 0 then 0 else f.2.val + 1) = 0
    rw [if_pos hzero]
  have hup' : hWeight x up = f.2.val + 1 := by
    change (if x (top f) = 0 then 0 else f.2.val + 1) = f.2.val + 1
    rw [if_neg hx]
  have hbelow : hWeight (x + square f) bot ≤ f.2.val := by
    unfold hWeight
    split <;> simp [bot]
  rw [he, he, hsame, hup, hup']
  omega

/-- The unit squares generate the binary cycle space of the rectangle. -/
theorem span_squares :
    Submodule.span (ZMod 2) (Set.range (square (a := a) (b := b))) =
      (SparseCycleBasis.boundary ends).ker := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact square_mem_cycle f
  · intro x hx
    suffices H : ∀ n (z : Edge a b → ZMod 2), measure z = n →
        z ∈ (SparseCycleBasis.boundary ends).ker →
        z ∈ Submodule.span (ZMod 2) (Set.range (square (a := a) (b := b))) by
      exact H (measure x) x rfl hx
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hn hz
      by_cases hh : ∃ f : Face a b, z (top f) ≠ 0
      · obtain ⟨f, hf⟩ := hh
        have hs := square_mem_cycle f
        have hlt : measure (z + square f) < n := hn ▸ weight_square_lt z f hf
        have hmem := ih _ hlt _ rfl ((SparseCycleBasis.boundary ends).ker.add_mem hz hs)
        simpa using (Submodule.span (ZMod 2) (Set.range square)).sub_mem hmem
          (Submodule.subset_span (Set.mem_range_self f))
      · rw [cycle_zero_of_horizontal_above_bottom_zero hz ?_]
        · exact Submodule.zero_mem _
        · intro i j hj
          let k : Fin b := ⟨j.val - 1, by omega⟩
          have hkj : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
          by_contra hf
          apply hh
          exact ⟨(i, k), by simpa [top, hkj] using hf⟩

end RectGridCycles

#print axioms RectGridCycles.square_mem_cycle
#print axioms RectGridCycles.square_family_sparse

#print axioms RectGridCycles.cycle_zero_of_horizontal_above_bottom_zero

#print axioms RectGridCycles.span_squares
end

end

-- CycleContraction
section

namespace CycleContraction

variable {R M N P : Type*} [Ring R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

/-- Contracting an edge set relaxes the boundary constraint by the span of
its edge boundaries. When the edge coordinates are projected out, every
vector satisfying that relaxed constraint is the image of an original cycle. -/
theorem map_relaxed_boundary (boundary : M →ₗ[R] N) (retain : M →ₗ[R] P)
    (contracted : Submodule R M) (hcontracted : contracted ≤ retain.ker) :
    ((contracted.map boundary).comap boundary).map retain = boundary.ker.map retain := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, heq⟩, rfl⟩
    refine ⟨x - z, LinearMap.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, heq, sub_self]
    · rw [map_sub, LinearMap.mem_ker.mp (hcontracted hz), sub_zero]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨0, contracted.zero_mem, by simp [LinearMap.mem_ker.mp hx]⟩, rfl⟩

/-- A quotient of a restricted edge space takes cycles onto cycles when
internal edge boundaries generate the necessary corrections in each fiber. -/
theorem map_restricted_cycles {Q : Type*} [AddCommGroup Q] [Module R Q]
    (boundary : M →ₗ[R] N) (retain : M →ₗ[R] P)
    (target : P →ₗ[R] Q) (fiber : N →ₗ[R] Q)
    (allowed internal : Submodule R M) (hinternal : internal ≤ allowed)
    (hforget : internal ≤ retain.ker)
    (hcommute : ∀ x ∈ allowed, fiber (boundary x) = target (retain x))
    (hlift : ∀ y, ∃ x ∈ allowed, retain x = y)
    (hcorrect : ∀ x ∈ allowed, fiber (boundary x) = 0 → boundary x ∈ internal.map boundary) :
    (boundary.ker ⊓ allowed).map retain = target.ker := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hallow⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← hcommute x hallow, LinearMap.mem_ker.mp hx, map_zero]
  · intro hy
    obtain ⟨x, hx, hr⟩ := hlift y
    have hb : fiber (boundary x) = 0 := by
      rw [hcommute x hx, hr, LinearMap.mem_ker.mp hy]
    obtain ⟨z, hz, he⟩ := hcorrect x hx hb
    refine ⟨x - z, ⟨LinearMap.mem_ker.mpr ?_, allowed.sub_mem hx (hinternal hz)⟩, ?_⟩
    · rw [map_sub, he, sub_self]
    · rw [map_sub, hr, LinearMap.mem_ker.mp (hforget hz), sub_zero]

end CycleContraction

#print axioms CycleContraction.map_relaxed_boundary

#print axioms CycleContraction.map_restricted_cycles

end

-- ConnectedFibers
section

namespace ConnectedFibers

open scoped BigOperators

variable {R V : Type*} [Ring R] [DecidableEq V]

/-- Vertex-coordinate vectors of sum zero in each root fiber are generated
by differences between vertices and their roots. -/
theorem mem_span_root_differences [Fintype V] (root : V → V) (x : V → R)
    (hx : ∀ v, ∑ u ∈ Finset.univ.filter (fun u => root u = v), x u = 0) :
    x ∈ Submodule.span R (Set.range fun u => Pi.single u 1 - Pi.single (root u) 1) := by
  let d (u : V) : V → R := Pi.single u 1 - Pi.single (root u) 1
  have heq : x = ∑ u, x u • d u := by
    ext v
    simp only [Finset.sum_apply, Pi.smul_apply, d, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib]
    have hself : (∑ u, x u • (Pi.single u 1 : V → R) v) = x v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv
        simp [huv]
      · simp
    have hroot : (∑ u, x u • (Pi.single (root u) 1 : V → R) v) = 0 := by
      rw [← hx v, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases he : root u = v
      · simp [he]
      · simp [he, Ne.symm he]
    rw [hself, hroot, sub_zero]
  refine heq ▸ ?_
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self u)))

/-- The differences across edges of a connected fiber generate the
difference between the endpoints of every walk in the fiber. -/
theorem endpoint_sub_mem {G : SimpleGraph V} (S : Submodule R (V → R))
    (hS : ∀ u v, G.Adj u v → Pi.single u 1 - Pi.single v 1 ∈ S)
    {u v : V} (p : G.Walk u v) : Pi.single u 1 - Pi.single v 1 ∈ S := by
  induction p with
  | nil => simp
  | @cons a b c e q ih =>
    have h := S.add_mem (hS a b e) ih
    rwa [sub_add_sub_cancel] at h

end ConnectedFibers

#print axioms ConnectedFibers.mem_span_root_differences
#print axioms ConnectedFibers.endpoint_sub_mem

end

-- BranchCycleProjection
section

namespace BranchCycleProjection

open Function
open scoped BigOperators

noncomputable section

variable {W E F : Type*} [Fintype W] [Fintype E] [Fintype F]
  [DecidableEq W] [DecidableEq E] [DecidableEq F]

/-- Every finite binary coordinate vector decomposes into its coordinate vectors. -/
private theorem sum_coordinates {I : Type*} [Fintype I] [DecidableEq I] (x : I → ZMod 2) :
    (∑ i, x i • (Pi.single i 1 : I → ZMod 2)) = x := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private def sumFibers (root : W → W) : (W → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
  ∑ w, (LinearMap.proj w).smulRight (Pi.single (root w) 1)

private theorem sumFibers_apply (root : W → W) (x : W → ZMod 2) (w : W) :
    sumFibers root x w = ∑ u ∈ Finset.univ.filter (fun u => root u = w), x u := by
  simp only [sumFibers, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_filter, Pi.single_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : root u = w
  · simp [h]
  · simp [h, Ne.symm h]

private theorem sumFibers_single (root : W → W) (u : W) :
    sumFibers root (Pi.single u 1) = Pi.single (root u) 1 := by
  simp only [sumFibers, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

def supported (s : Set E) : Submodule (ZMod 2) (E → ZMod 2) :=
  ⨅ j : {j // j ∉ s}, (LinearMap.proj j.val : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2).ker

omit [Fintype E] [DecidableEq E] in
theorem mem_supported {s : Set E} {x : E → ZMod 2} :
    x ∈ supported s ↔ ∀ j ∉ s, x j = 0 := by
  simp [supported, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

omit [DecidableEq E] in
theorem supported_eq_constraints (s : Set E) [DecidablePred (· ∈ s)] :
    supported s = ⨅ j ∈ Finset.univ.filter (fun j => j ∉ s),
      (LinearMap.proj j : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2).ker := by
  ext x
  simp [mem_supported, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Keeping the specified edges and contracting connected fibers takes the
restricted host cycles onto the cycles of the graph on fiber roots. -/
theorem project_cycles (ends : E → W × W) (target : F → W × W)
    (keep : F → E) (hinj : Injective keep) (root : W → W) (internal : Set E)
    (hdisjoint : Disjoint internal (Set.range keep))
    (hinternal : ∀ j ∈ internal, root (ends j).1 = root (ends j).2)
    (hkeep : ∀ f, let u := root (ends (keep f)).1; let v := root (ends (keep f)).2;
      target f = (u, v) ∨ target f = (v, u))
    (G : SimpleGraph W)
    (hwalk : ∀ w, G.Reachable w (root w))
    (hedge : ∀ u v, G.Adj u v → ∃ j ∈ internal, ends j = (u, v) ∨ ends j = (v, u)) :
    ((SparseCycleBasis.boundary ends).ker ⊓ supported (internal ∪ Set.range keep)).map
      (LinearMap.funLeft (ZMod 2) (ZMod 2) keep) = (SparseCycleBasis.boundary target).ker := by
  classical
  let allowed := supported (internal ∪ Set.range keep)
  let S := supported internal
  let boundary := SparseCycleBasis.boundary ends
  let retain := LinearMap.funLeft (ZMod 2) (ZMod 2) keep
  have single_mem {s : Set E} {j : E} (hj : j ∈ s) :
      (Pi.single j 1 : E → ZMod 2) ∈ supported s := by
    apply mem_supported.mpr
    intro k hk
    have hne : k ≠ j := fun h => hk (h.symm ▸ hj)
    simp [hne]
  have hchar : ∀ x : ZMod 2, x + x = 0 := by decide
  apply CycleContraction.map_restricted_cycles boundary retain (SparseCycleBasis.boundary target)
    (sumFibers root) allowed S
  · intro x hx
    exact mem_supported.mpr fun j hj => mem_supported.mp hx j (fun h => hj (Or.inl h))
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext f
    exact mem_supported.mp hx _ (fun hf =>
      Set.disjoint_left.mp hdisjoint hf (Set.mem_range_self f))
  · intro x hx
    have hsingle (j : E) (hj : j ∈ internal ∪ Set.range keep) :
        sumFibers root (boundary (Pi.single j 1)) =
          SparseCycleBasis.boundary target (retain (Pi.single j 1)) := by
      change sumFibers root (SparseCycleBasis.boundary ends (Pi.single j 1)) = _
      rw [SparseCycleBasis.boundary_single, map_add, sumFibers_single, sumFibers_single]
      rcases hj with hj | ⟨f, rfl⟩
      · have hz : retain (Pi.single j 1) = 0 := by
          ext f
          have hne : keep f ≠ j := fun h =>
            Set.disjoint_left.mp hdisjoint hj ⟨f, h⟩
          change (Pi.single j 1 : E → ZMod 2) (keep f) = 0
          simp [hne]
        rw [hz, map_zero, hinternal j hj]
        exact funext fun _ => hchar _
      · have heq : retain (Pi.single (keep f) 1) = Pi.single f 1 := by
          ext g
          change (Pi.single (keep f) 1 : E → ZMod 2) (keep g) = _
          simp only [Pi.single_apply, hinj.eq_iff]
        rw [heq, SparseCycleBasis.boundary_single]
        rcases hkeep f with he | he <;> simp [he, add_comm]
    conv_lhs => rw [← sum_coordinates x]
    conv_rhs => rw [← sum_coordinates x]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ internal ∪ Set.range keep
    · rw [hsingle j hj]
    · simp [mem_supported.mp hx j hj]
  · intro y
    let x := ∑ f, y f • (Pi.single (keep f) 1 : E → ZMod 2)
    refine ⟨x, Submodule.sum_mem _ (fun f _ => Submodule.smul_mem _ _
      (single_mem (Or.inr (Set.mem_range_self f)))), ?_⟩
    have heq (f : F) : retain (Pi.single (keep f) 1) = Pi.single f 1 := by
      ext g
      change (Pi.single (keep f) 1 : E → ZMod 2) (keep g) = _
      simp only [Pi.single_apply, hinj.eq_iff]
    simpa [x, map_sum, map_smul, heq] using sum_coordinates y
  · intro x _ hx
    have hgen : ∀ u v, G.Adj u v →
        Pi.single u 1 - Pi.single v 1 ∈ S.map boundary := by
      intro u v huv
      obtain ⟨j, hj, he⟩ := hedge u v huv
      have htwo : ∀ z : W → ZMod 2, -z = z := by
        intro z
        ext w
        change -z w = z w
        exact (neg_eq_iff_add_eq_zero).mpr (hchar _)
      refine ⟨Pi.single j 1, single_mem hj, ?_⟩
      change SparseCycleBasis.boundary ends (Pi.single j 1) = _
      rw [SparseCycleBasis.boundary_single, sub_eq_add_neg, htwo]
      rcases he with he | he <;> simp [he, add_comm]
    apply (Submodule.span_le.mpr ?_) (ConnectedFibers.mem_span_root_differences root
      (boundary x) (fun w => (sumFibers_apply root (boundary x) w).symm.trans (congrFun hx w)))
    rintro _ ⟨w, rfl⟩
    exact ConnectedFibers.endpoint_sub_mem _ hgen (hwalk w).some

end

end BranchCycleProjection

#print axioms BranchCycleProjection.project_cycles

end

-- RectGridMinorBound
section

namespace RectGridMinorBound

/-- For a grid minor, the combinatorial work is to identify the cycle space
as the projection of grid cycles after imposing the deleted coordinates. -/
theorem edge_bound_of_cycle_image {a b : ℕ} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (ends : E → V × V) (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (hparallel : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    (keep : E → RectGridCycles.Edge a b) (deleted : Finset (RectGridCycles.Edge a b))
    (himage : (((SparseCycleBasis.boundary (RectGridCycles.ends (a := a) (b := b))).ker) ⊓
      (⨅ j ∈ deleted, (LinearMap.proj j : (RectGridCycles.Edge a b → ZMod 2) →ₗ[ZMod 2] ZMod 2).ker)).map
      (LinearMap.funLeft (ZMod 2) (ZMod 2) keep) = (SparseCycleBasis.boundary ends).ker) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  let φ (j : RectGridCycles.Edge a b) : (RectGridCycles.Edge a b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj j
  have sparse (j : RectGridCycles.Edge a b) :
      (SparseCycleDeletion.support RectGridCycles.square (φ j)).card ≤ 2 :=
    RectGridCycles.square_family_sparse j
  obtain ⟨d, hd, hs⟩ := SparseCycleDeletion.exists_generators_after_delete_finset
    RectGridCycles.square φ sparse deleted
  let M := LinearMap.funLeft (ZMod 2) (ZMod 2) keep
  let g (i : RectGridCycles.Face a b) := M (d i)
  refine SparseEdgeBound.edge_card_le_three_mul_of_ambient ends hloop hparallel g ?_
    (fun e => hs (keep e))
  have hg : Submodule.span (ZMod 2) (Set.range g) = (Submodule.span (ZMod 2) (Set.range d)).map M := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨d i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [hg, hd, RectGridCycles.span_squares]
  exact himage

end RectGridMinorBound

#print axioms RectGridMinorBound.edge_bound_of_cycle_image

end

-- RectGridModel
section

namespace RectGridModel

open GridApproximation RectGridCycles

/-- Adjacency in the integer grid moves by one unit in one coordinate. -/
theorem grid_adj_iff {p q : GridPoint} :
    grid.Adj p q ↔
      (p.2 = q.2 ∧ p.1 + 1 = q.1) ∨ (p.2 = q.2 ∧ q.1 + 1 = p.1) ∨
      (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (p.1 = q.1 ∧ q.2 + 1 = p.2) := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  change ((px, py) ≠ (qx, qy) ∧
    (((px = qx ∧ |py - qy| ≤ 1) ∨ (py = qy ∧ |px - qx| ≤ 1)) ∨
      ((qx = px ∧ |qy - py| ≤ 1) ∨ (qy = py ∧ |qx - px| ≤ 1)))) ↔
      (py = qy ∧ px + 1 = qx) ∨ (py = qy ∧ qx + 1 = px) ∨
      (px = qx ∧ py + 1 = qy) ∨ (px = qx ∧ qy + 1 = py)
  simp only [ne_eq, Prod.mk.injEq, abs_le]
  constructor <;> intro h <;> omega

variable {a b : ℕ}

def toGrid (origin : GridPoint) (p : Vertex a b) : GridPoint :=
  (origin.1 + p.1.val, origin.2 + p.2.val)

/-- A finite rectangle captures every point in its coordinate bounds. -/
theorem mem_range_toGrid (origin p : GridPoint)
    (hx : origin.1 ≤ p.1 ∧ p.1 ≤ origin.1 + a)
    (hy : origin.2 ≤ p.2 ∧ p.2 ≤ origin.2 + b) :
    p ∈ Set.range (toGrid (a := a) (b := b) origin) := by
  have ha : ((p.1 - origin.1).toNat : ℤ) = p.1 - origin.1 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hx.1)
  have hb : ((p.2 - origin.2).toNat : ℤ) = p.2 - origin.2 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hy.1)
  refine ⟨(⟨(p.1 - origin.1).toNat, by omega⟩,
    ⟨(p.2 - origin.2).toNat, by omega⟩), Prod.ext ?_ ?_⟩
  · change origin.1 + ((p.1 - origin.1).toNat : ℤ) = p.1
    omega
  · change origin.2 + ((p.2 - origin.2).toNat : ℤ) = p.2
    omega

theorem toGrid_injective (origin : GridPoint) : Function.Injective (toGrid (a := a) (b := b) origin) := by
  intro p q eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  change origin.1 + (p.1.val : ℤ) = origin.1 + q.1.val at hx
  change origin.2 + (p.2.val : ℤ) = origin.2 + q.2.val at hy
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Every finite set of integer grid vertices is contained in a rectangle. -/
theorem finite_subset_rectangle {S : Set GridPoint} (hS : S.Finite) :
    ∃ (a b : ℕ) (origin : GridPoint), S ⊆ Set.range (toGrid (a := a) (b := b) origin) := by
  classical
  let bound := ∑ p ∈ hS.toFinset, (p.1.natAbs + p.2.natAbs)
  refine ⟨2 * bound, 2 * bound, (- (bound : ℤ), - (bound : ℤ)), ?_⟩
  intro p hp
  have hp' : p ∈ hS.toFinset := hS.mem_toFinset.mpr hp
  have h : p.1.natAbs + p.2.natAbs ≤ bound := Finset.single_le_sum
    (f := fun q : GridPoint => q.1.natAbs + q.2.natAbs) (fun _ _ => Nat.zero_le _) hp'
  apply mem_range_toGrid
  · change -(bound : ℤ) ≤ p.1 ∧ p.1 ≤ -(bound : ℤ) + (2 * bound : ℕ)
    omega
  · change -(bound : ℤ) ≤ p.2 ∧ p.2 ≤ -(bound : ℤ) + (2 * bound : ℕ)
    omega

/-- Adjacent rectangle vertices are the endpoints of a rectangle edge in
one of its two orientations. -/
theorem exists_edge_of_adj (origin : GridPoint) (p q : Vertex a b)
    (hadj : grid.Adj (toGrid origin p) (toGrid origin q)) :
    ∃ j : Edge a b, ends j = (p, q) ∨ ends j = (q, p) := by
  have horiz (x y : Vertex a b) (h₂ : x.2 = y.2)
      (h₁ : x.1.val + 1 = y.1.val) : ∃ j : Edge a b, ends j = (x, y) := by
    refine ⟨Sum.inl (⟨x.1.val, by omega⟩, x.2), Prod.ext ?_ ?_⟩
    · exact Prod.ext (Fin.ext rfl) rfl
    · exact Prod.ext (Fin.ext h₁) h₂
  have vert (x y : Vertex a b) (h₁ : x.1 = y.1)
      (h₂ : x.2.val + 1 = y.2.val) : ∃ j : Edge a b, ends j = (x, y) := by
    refine ⟨Sum.inr (x.1, ⟨x.2.val, by omega⟩), Prod.ext ?_ ?_⟩
    · exact Prod.ext rfl (Fin.ext rfl)
    · exact Prod.ext h₁ (Fin.ext h₂)
  rcases grid_adj_iff.mp hadj with ⟨h₂, h₁⟩ | ⟨h₂, h₁⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  all_goals simp only [toGrid, add_right_inj] at h₁ h₂
  · obtain ⟨j, hj⟩ := horiz p q (Fin.ext (by omega)) (by omega)
    exact ⟨j, Or.inl hj⟩
  · obtain ⟨j, hj⟩ := horiz q p (Fin.ext (by omega)) (by omega)
    exact ⟨j, Or.inr hj⟩
  · obtain ⟨j, hj⟩ := vert p q (Fin.ext (by omega)) (by omega)
    exact ⟨j, Or.inl hj⟩
  · obtain ⟨j, hj⟩ := vert q p (Fin.ext (by omega)) (by omega)
    exact ⟨j, Or.inr hj⟩

end RectGridModel

#print axioms RectGridModel.exists_edge_of_adj

end

-- RectGridBranchBound
section

namespace RectGridBranchBound

open Function Set SimpleGraph
open RectGridCycles BranchCycleProjection

/-- Pairwise disjoint connected branch sets with a designated rectangle
edge for each target edge give the linear planar edge bound. -/
theorem edge_bound {a b : ℕ} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (target : E → V × V) (hne : ∀ e, (target e).1 ≠ (target e).2)
    (hparallel : ∀ e f, target e = target f ∨ target e = (target f).swap → e = f)
    (G : SimpleGraph (Vertex a b))
    (hG : ∀ u v, G.Adj u v → ∃ j : Edge a b, ends j = (u, v) ∨ ends j = (v, u))
    (S : V → Set (Vertex a b)) (hS : ∀ v, (G.induce (S v)).Connected)
    (hdisj : ∀ v w, v ≠ w → Disjoint (S v) (S w))
    (keep : E → Edge a b) (hkeep : Injective keep)
    (hends : ∀ e, let x := (ends (keep e)).1; let y := (ends (keep e)).2;
      (x ∈ S (target e).1 ∧ y ∈ S (target e).2) ∨
      (y ∈ S (target e).1 ∧ x ∈ S (target e).2)) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  have hs_nonempty (v : V) : (S v).Nonempty := by
    obtain ⟨x, hx⟩ := (hS v).nonempty
    exact ⟨x, hx⟩
  choose r hr using hs_nonempty
  have r_inj : Injective r := by
    intro v w h
    by_contra hn
    exact Set.disjoint_left.mp (hdisj v w hn) (hr v) (h.symm ▸ hr w)
  let root (x : Vertex a b) := if h : ∃ v, x ∈ S v then r h.choose else x
  have root_of {x : Vertex a b} {v : V} (hx : x ∈ S v) : root x = r v := by
    let h : ∃ w, x ∈ S w := ⟨v, hx⟩
    have he : h.choose = v := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisj _ _ hn) h.choose_spec hx
    dsimp [root]
    rw [dif_pos h, he]
  let internal : Set (Edge a b) := {e | root (ends e).1 = root (ends e).2}
  let H : SimpleGraph (Vertex a b) :=
    { Adj := fun u v => G.Adj u v ∧ root u = root v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hw (x : Vertex a b) : H.Reachable x (root x) := by
    by_cases h : ∃ v, x ∈ S v
    · obtain ⟨v, hx⟩ := h
      rw [root_of hx]
      let lift : (G.induce (S v)) →g H :=
        ⟨Subtype.val, fun {u w} hu => ⟨hu, (root_of u.property).trans (root_of w.property).symm⟩⟩
      exact ((hS v) ⟨x, hx⟩ ⟨r v, hr v⟩).map lift
    · have he : root x = x := dif_neg h
      rw [he]
  have hEdge (u v : Vertex a b) (h : H.Adj u v) :
      ∃ j ∈ internal, ends j = (u, v) ∨ ends j = (v, u) := by
    obtain ⟨j, hj⟩ := hG u v h.1
    refine ⟨j, ?_, hj⟩
    rcases hj with hj | hj
    · exact show root (ends j).1 = root (ends j).2 by rw [hj]; exact h.2
    · exact show root (ends j).1 = root (ends j).2 by rw [hj]; exact h.2.symm
  have hroot (e : E) :
      (root (ends (keep e)).1 = r (target e).1 ∧ root (ends (keep e)).2 = r (target e).2) ∨
      (root (ends (keep e)).1 = r (target e).2 ∧ root (ends (keep e)).2 = r (target e).1) := by
    rcases hends e with h | h
    · exact Or.inl ⟨root_of h.1, root_of h.2⟩
    · exact Or.inr ⟨root_of h.2, root_of h.1⟩
  have hdis : Disjoint internal (Set.range keep) := by
    apply Set.disjoint_left.mpr
    rintro _ he ⟨e, rfl⟩
    change root (ends (keep e)).1 = root (ends (keep e)).2 at he
    rcases hroot e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hne e (r_inj (h₁.symm.trans (he.trans h₂)))
    · exact hne e (r_inj (h₂.symm.trans (he.symm.trans h₁)))
  have ht (e : E) : let u := root (ends (keep e)).1; let v := root (ends (keep e)).2;
      (r (target e).1, r (target e).2) = (u, v) ∨ (r (target e).1, r (target e).2) = (v, u) := by
    rcases hroot e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (Prod.ext h₁.symm h₂.symm)
    · exact Or.inr (Prod.ext h₂.symm h₁.symm)
  have heq := project_cycles ends (fun e => (r (target e).1, r (target e).2))
    keep hkeep root internal hdis (fun _ h => h) ht H hw hEdge
  rw [supported_eq_constraints, SparseCycleBasis.ker_boundary_relabel target r r_inj] at heq
  exact RectGridMinorBound.edge_bound_of_cycle_image target hne hparallel keep _ heq

end RectGridBranchBound

#print axioms RectGridBranchBound.edge_bound

end

-- IntegerGridBranchBound
section

namespace IntegerGridBranchBound

open Function Set SimpleGraph
open GridApproximation RectGridModel RectGridCycles

/-- A finite family of branch sets and connecting edges in the integer
grid fits in a rectangle, so the rectangular bound also applies to it. -/
theorem edge_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (target : E → V × V) (hne : ∀ e, (target e).1 ≠ (target e).2)
    (hparallel : ∀ e f, target e = target f ∨ target e = (target f).swap → e = f)
    (S : V → Set GridPoint) (hS : ∀ v, (S v).Finite ∧ (grid.induce (S v)).Connected)
    (hdisj : ∀ v w, v ≠ w → Disjoint (S v) (S w))
    (first last : E → GridPoint) (hfl : ∀ e, first e ∈ S (target e).1 ∧ last e ∈ S (target e).2 ∧
      grid.Adj (first e) (last e))
    (hinj : Injective (fun e => s(first e, last e))) :
    Fintype.card E ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨a, b, origin, hh⟩ := finite_subset_rectangle (finite_iUnion fun v => (hS v).1)
  let m := toGrid (a := a) (b := b) origin
  let G := grid.comap m
  let B (v : V) := m ⁻¹' S v
  have within {v : V} {x : GridPoint} (hx : x ∈ S v) : x ∈ range m :=
    hh (mem_iUnion.mpr ⟨v, hx⟩)
  have conn (v : V) : (G.induce (B v)).Connected := by
    have have_preimage (x : S v) : ∃ t : B v, m t.val = x.val := by
      obtain ⟨q, hq⟩ := within x.property
      exact ⟨⟨q, show m q ∈ S v from hq.symm ▸ x.property⟩, hq⟩
    choose g hg using have_preimage
    let hom : grid.induce (S v) →g G.induce (B v) :=
      ⟨g, fun {x y} h => by
        change grid.Adj (m (g x).val) (m (g y).val)
        rw [hg, hg]
        exact h⟩
    apply Connected.map hom _ (hS v).2
    intro x
    let y : S v := ⟨m x.val, x.property⟩
    exact ⟨y, Subtype.ext (toGrid_injective origin (hg y))⟩
  have disjointB (v w : V) (hv : v ≠ w) : Disjoint (B v) (B w) :=
    Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hdisj v w hv) h h'
  have liftFirst (e : E) : ∃ x : Vertex a b, m x = first e := within (hfl e).1
  have liftLast (e : E) : ∃ x : Vertex a b, m x = last e := within (hfl e).2.1
  choose x hx using liftFirst
  choose y hy using liftLast
  have hadj (e : E) : grid.Adj (m (x e)) (m (y e)) := by rw [hx, hy]; exact (hfl e).2.2
  choose keep hk using fun e => exists_edge_of_adj origin _ _ (hadj e)
  have hm (e : E) : s(m (ends (keep e)).1, m (ends (keep e)).2) = s(first e, last e) := by
    rcases hk e with h | h <;> rw [h] <;> simp only [hx, hy]
    exact Sym2.eq_swap
  have keep_inj : Injective keep := fun e f h => hinj ((hm e).symm.trans (h ▸ hm f))
  have hB (e : E) : let u := (ends (keep e)).1; let v := (ends (keep e)).2;
      (u ∈ B (target e).1 ∧ v ∈ B (target e).2) ∨ (v ∈ B (target e).1 ∧ u ∈ B (target e).2) := by
    have hfirst : x e ∈ B (target e).1 := by change m (x e) ∈ S _; rw [hx]; exact (hfl e).1
    have hlast : y e ∈ B (target e).2 := by change m (y e) ∈ S _; rw [hy]; exact (hfl e).2.1
    dsimp
    rcases hk e with h | h <;> rw [h]
    · exact Or.inl ⟨hfirst, hlast⟩
    · exact Or.inr ⟨hfirst, hlast⟩
  exact RectGridBranchBound.edge_bound target hne hparallel G
    (exists_edge_of_adj origin) B conn disjointB keep keep_inj hB

end IntegerGridBranchBound

#print axioms IntegerGridBranchBound.edge_bound

end

-- FirstLastContact
section

namespace FirstLastContact

open Set

/-- An arc that visits the interior of a closed metric ball and has endpoints
outside it has first and last contacts on the sphere. The untouched parts of
the arc lie strictly outside the ball. -/
theorem exists_first_last_contact {X : Type*} [PseudoMetricSpace X]
    (arc : unitInterval → X) (hcont : Continuous arc) (c : X) (r : ℝ)
    (hleft : r < dist (arc 0) c) (hright : r < dist (arc 1) c)
    {t : unitInterval} (ht : dist (arc t) c < r) :
    ∃ (s u : unitInterval), s < t ∧ t < u ∧
      dist (arc s) c = r ∧ dist (arc u) c = r ∧
      (∀ a < s, r < dist (arc a) c) ∧ (∀ a > u, r < dist (arc a) c) := by
  let f (z : unitInterval) := dist (arc z) c
  have hf : Continuous f := hcont.dist continuous_const
  let visits := {z | f z ≤ r}
  have hclosed : IsClosed visits := isClosed_le hf continuous_const
  have hcompact := hclosed.isCompact
  have hne : visits.Nonempty := ⟨t, ht.le⟩
  obtain ⟨s, hs⟩ := hcompact.exists_isLeast hne
  obtain ⟨u, hu⟩ := hcompact.exists_isGreatest hne
  have hs' : f s = r := by
    apply hs.1.antisymm
    by_contra! hlt
    obtain ⟨a, ha, heq⟩ := intermediate_value_Icc' (a := 0) (b := s)
      (bot_le : (⊥ : unitInterval) ≤ s) hf.continuousOn ⟨hlt.le, hleft.le⟩
    have he := (hs.2 (show a ∈ visits from heq.le)).antisymm ha.2
    exact hlt.ne (he ▸ heq)
  have hu' : f u = r := by
    apply hu.1.antisymm
    by_contra! hlt
    obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (a := u) (b := 1)
      (le_top : u ≤ (⊤ : unitInterval)) hf.continuousOn ⟨hlt.le, hright.le⟩
    have he := ha.1.antisymm (hu.2 (show a ∈ visits from heq.le))
    exact hlt.ne (he.symm ▸ heq)
  refine ⟨s, u, (hs.2 (show t ∈ visits from ht.le)).lt_of_ne ?_,
    (hu.2 (show t ∈ visits from ht.le)).lt_of_ne ?_, hs', hu', ?_, ?_⟩
  · intro h
    exact ht.ne (h ▸ hs')
  · intro h
    exact ht.ne (h.symm ▸ hu')
  · intro a ha
    exact lt_of_not_ge (fun h => ha.not_ge (hs.2 h))
  · intro a ha
    exact lt_of_not_ge (fun h => ha.not_ge (hu.2 h))

end FirstLastContact

#print axioms FirstLastContact.exists_first_last_contact

end

-- IsolatingDisk
section

namespace IsolatingDisk

open Metric Set

/-- A finite family of closed obstacles avoiding a point also avoids some
positive-radius closed ball about it. -/
theorem exists_closedBall {X : Type*} [MetricSpace X] {I : Type*} [Finite I]
    (x : X) (F : I → Set X) (hF : ∀ i, IsClosed (F i)) (hx : ∀ i, x ∉ F i) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, Disjoint (closedBall x r) (F i) := by
  let U := ⋂ i, (F i)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (hF i).isOpen_compl
  have hxU : x ∈ U := mem_iInter.mpr hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨r / 2, half_pos hr, fun i => Set.disjoint_left.mpr ?_⟩
  intro y hy hyF
  exact (mem_iInter.mp (hsub (Metric.closedBall_subset_ball (half_lt_self hr) hy)) i) hyF

/-- One can isolate an intersection point from all other marked points
and all paths belonging to a finite family that misses it. -/
theorem isolate_finite_arcs {X I : Type*} [MetricSpace X] [Finite I]
    (c : X) (arc : I → unitInterval → X) (hcont : ∀ i, Continuous (arc i))
    (markers : Set X) (hfinite : markers.Finite) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (closedBall c r) (markers \ {c}) ∧
      ∀ i, c ∉ Set.range (arc i) → Disjoint (closedBall c r) (Set.range (arc i)) := by
  classical
  let Miss := {i : I // c ∉ Set.range (arc i)}
  let F : Option Miss → Set X
    | none => markers \ {c}
    | some i => Set.range (arc i.val)
  have hc : ∀ i, IsClosed (F i) := by
    intro i
    cases i with
    | none => exact (hfinite.subset Set.sdiff_subset).isClosed
    | some j => exact (isCompact_range (hcont j.val)).isClosed
  have hx : ∀ i, c ∉ F i := by
    intro i
    cases i with
    | none => exact fun hc => hc.2 rfl
    | some j => exact j.property
  obtain ⟨r, hr, hdis⟩ := exists_closedBall c F hc hx
  exact ⟨r, hr, hdis none, fun i hi => hdis (some ⟨i, hi⟩)⟩

end IsolatingDisk

#print axioms IsolatingDisk.isolate_finite_arcs

end

-- ArcDiskCuts
section

namespace ArcDiskCuts

open Function Metric Set

/-- Cut each arc passing through a selected point at its first and last
contact with one common sphere. The boundary markers are pairwise distinct
and all outside portions and untouched arcs avoid the ball interior. -/
theorem exists_cuts {X I : Type*} [MetricSpace X] [Finite I]
    (c : X) (arc : I → unitInterval → X)
    (hcont : ∀ i, Continuous (arc i)) (hinj : ∀ i, Injective (arc i))
    (markers : Set X) (hfinite : markers.Finite)
    (hinter : ∀ i j, i ≠ j → range (arc i) ∩ range (arc j) ⊆ markers)
    (hend : ∀ i, arc i 0 ∈ markers \ {c} ∧ arc i 1 ∈ markers \ {c}) :
    let M := {i : I // c ∈ range (arc i)}
    ∃ (r : ℝ) (left right : M → unitInterval), 0 < r ∧
      Disjoint (closedBall c r) (markers \ {c}) ∧
      (∀ i, c ∉ range (arc i) → Disjoint (closedBall c r) (range (arc i))) ∧
      (∀ i, 0 < left i ∧ left i < right i ∧ right i < 1 ∧
        dist (arc i.val (left i)) c = r ∧ dist (arc i.val (right i)) c = r ∧
        (∀ t < left i, r < dist (arc i.val t) c) ∧
        (∀ t > right i, r < dist (arc i.val t) c)) ∧
      Injective (fun i : M × Bool => arc i.1.val (if i.2 then right i.1 else left i.1)) := by
  classical
  intro M
  obtain ⟨r, hr, hmark, havoid⟩ := IsolatingDisk.isolate_finite_arcs c arc hcont markers hfinite
  have one (i : M) : ∃ s u : unitInterval, 0 < s ∧ s < u ∧ u < 1 ∧
      dist (arc i.val s) c = r ∧ dist (arc i.val u) c = r ∧
      (∀ t < s, r < dist (arc i.val t) c) ∧ (∀ t > u, r < dist (arc i.val t) c) := by
    obtain ⟨t, htc⟩ := i.property
    have hzero : r < dist (arc i.val 0) c := lt_of_not_ge
      (fun h => Set.disjoint_left.mp hmark (mem_closedBall.mpr h) (hend i.val).1)
    have hone : r < dist (arc i.val 1) c := lt_of_not_ge
      (fun h => Set.disjoint_left.mp hmark (mem_closedBall.mpr h) (hend i.val).2)
    have ht : dist (arc i.val t) c < r := by simpa [htc] using hr
    obtain ⟨s, u, hs, hu, hds, hdu, hbefore, hafter⟩ :=
      FirstLastContact.exists_first_last_contact (arc i.val) (hcont i.val) c r hzero hone ht
    refine ⟨s, u, ?_, hs.trans hu, ?_, hds, hdu, hbefore, hafter⟩
    · exact lt_of_le_of_ne (show (0 : unitInterval) ≤ s from s.property.1)
        (fun h => hzero.ne (h ▸ hds).symm)
    · exact lt_of_le_of_ne (show u ≤ (1 : unitInterval) from u.property.2)
        (fun h => hone.ne (h ▸ hdu).symm)
  choose left right hpieces using one
  refine ⟨r, left, right, hr, hmark, havoid, hpieces, ?_⟩
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  change arc i.val (if p then right i else left i) =
    arc j.val (if q then right j else left j) at h
  have hdist (i : M) (b : Bool) : dist (arc i.val (if b then right i else left i)) c = r := by
    cases b
    · exact (hpieces i).2.2.2.1
    · exact (hpieces i).2.2.2.2.1
  have hij : i = j := by
    by_contra hn
    let x := arc i.val (if p then right i else left i)
    have hx : x ∈ markers := hinter i.val j.val (fun he => hn (Subtype.ext he))
      ⟨mem_range_self _, ⟨_, h.symm⟩⟩
    have hd : dist x c = r := hdist i p
    have hxc : x ≠ c := fun he => hr.ne (by simpa [he] using hd)
    exact Set.disjoint_left.mp hmark (mem_closedBall.mpr hd.le) ⟨hx, hxc⟩
  subst j
  have he := hinj i.val h
  have hpq : p = q := by
    cases p <;> cases q
    · rfl
    · exact False.elim ((hpieces i).2.1.ne he)
    · exact False.elim ((hpieces i).2.1.ne he.symm)
    · rfl
  exact Prod.ext rfl hpq

end ArcDiskCuts

#print axioms ArcDiskCuts.exists_cuts

end

-- ChordPair
section

namespace ChordPair

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Of the original pairing and the pairing obtained by swapping two
endpoints, one has disjoint open segments. Three of the four marks must
be affinely independent. -/
theorem disjoint_pairing (a b c d : V) (hind : LinearIndependent ℝ ![b - a, c - a]) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) ∨
    Disjoint (openSegment ℝ a d) (openSegment ℝ c b) := by
  by_contra! h
  obtain ⟨p, hpab, hpcd⟩ := Set.not_disjoint_iff_nonempty_inter.mp h.1
  obtain ⟨q, hqad, hqcb⟩ := Set.not_disjoint_iff_nonempty_inter.mp h.2
  rw [openSegment_eq_image'] at hpab hqad
  rw [openSegment_eq_image] at hpcd hqcb
  obtain ⟨s, _, hs⟩ := hpab
  obtain ⟨t, ht, htp⟩ := hpcd
  obtain ⟨u, hu, huq⟩ := hqad
  obtain ⟨v, hv, hvq⟩ := hqcb
  have h₁ : s • (b - a) - ((1 - t) • (c - a) + t • (d - a)) = 0 := by
    calc
      _ = (a + s • (b - a)) - ((1 - t) • c + t • d) := by module
      _ = 0 := by exact sub_eq_zero.mpr (hs.trans htp.symm)
  have h₂ : u • (d - a) - ((1 - v) • (c - a) + v • (b - a)) = 0 := by
    calc
      _ = (a + u • (d - a)) - ((1 - v) • c + v • b) := by module
      _ = 0 := by exact sub_eq_zero.mpr (huq.trans hvq.symm)
  let k := -(u * (1 - t) + t * (1 - v))
  have he : (u * s - t * v) • (b - a) + k • (c - a) = 0 := by
    calc
      _ = u • (s • (b - a) - ((1 - t) • (c - a) + t • (d - a))) +
          t • (u • (d - a) - ((1 - v) • (c - a) + v • (b - a))) := by
        unfold k
        module
      _ = 0 := by rw [h₁, h₂]; simp
  have hk : k < 0 := neg_neg_of_pos (add_pos (mul_pos hu.1 (sub_pos.mpr ht.2))
    (mul_pos ht.1 (sub_pos.mpr hv.2)))
  exact hk.ne (hind.eq_zero_of_pair he).2

end ChordPair

#print axioms ChordPair.disjoint_pairing

end

-- SphereChords
section

namespace SphereChords

open EuclideanGeometry Metric Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem mem_line_of_mem_segment {a b x : V} (hx : x ∈ segment ℝ a b) :
    x ∈ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private theorem sphere_not_mem_segment {s : Sphere V} {x y z : V}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : z ∉ segment ℝ x y := by
  intro hm
  have hh := openSegment_subset_ball_of_ne
    (mem_closedBall.mpr (le_of_eq hx)) (mem_closedBall.mpr (le_of_eq hy)) hxy
    (mem_openSegment_of_ne_left_right hzx.symm hzy.symm hm)
  exact (mem_ball.mp hh).ne hz

/-- Two chords with distinct spherical boundary markers have at most
one common point. -/
theorem chord_intersection_subsingleton {s : Sphere V} {a b c d : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (segment ℝ a b ∩ segment ℝ c d).Subsingleton := by
  intro x hx y hy
  by_contra hn
  have hline₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (mem_line_of_mem_segment hx.1) (mem_line_of_mem_segment hy.1) hn
  have hline₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (mem_line_of_mem_segment hx.2) (mem_line_of_mem_segment hy.2) hn
  have hline : line[ℝ, c, d] = line[ℝ, a, b] := hline₂.symm.trans hline₁
  have hcl : c ∈ line[ℝ, a, b] := hline ▸ left_mem_affineSpan_pair ℝ c d
  have hcol := collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ a b) hcl (right_mem_affineSpan_pair ℝ a b)
  have hbtw := wbtw_of_collinear_of_dist_center_le_radius hcol ha (le_of_eq hc) hb hab
  exact sphere_not_mem_segment ha hb hc hab hac.symm hbc.symm (mem_segment_iff_wbtw.mpr hbtw)

/-- Three distinct points on an inner-product sphere determine two
linearly independent directions. -/
theorem independent_directions {s : Sphere V} {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ ![b - a, c - a] := by
  let p : Fin 3 → V := ![a, b, c]
  have hp : Set.range p ⊆ (s : Set V) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have hi : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 3)).mp
    (s.cospherical.affineIndependent hp hi)
  have he := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))).mpr h
  have heq : ((fun i => p i.val -ᵥ p 0) ∘ ⇑(finSuccAboveEquiv (0 : Fin 3))) =
      ![b - a, c - a] := by
    funext i
    fin_cases i <;> rfl
  rw [← heq]
  exact he

/-- Distinct boundary markers admit a nonintersecting pairing of the
two original chords or the two chords after swapping endpoints. -/
theorem disjoint_pairing {s : Sphere V} {a b c d : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) ∨
    Disjoint (segment ℝ a d) (segment ℝ c b) := by
  have close {x y z w : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hw : w ∈ s)
      (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
      (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
      (hopen : Disjoint (openSegment ℝ x y) (openSegment ℝ z w)) :
      Disjoint (segment ℝ x y) (segment ℝ z w) := by
    apply Set.disjoint_left.mpr
    intro k hk hk'
    have hkx : k ≠ x := fun h => sphere_not_mem_segment hz hw hx hzw hxz hxw (h ▸ hk')
    have hky : k ≠ y := fun h => sphere_not_mem_segment hz hw hy hzw hyz hyw (h ▸ hk')
    have hkz : k ≠ z := fun h => sphere_not_mem_segment hx hy hz hxy hxz.symm hyz.symm (h ▸ hk)
    have hkw : k ≠ w := fun h => sphere_not_mem_segment hx hy hw hxy hxw.symm hyw.symm (h ▸ hk)
    exact Set.disjoint_left.mp hopen (mem_openSegment_of_ne_left_right hkx.symm hky.symm hk)
      (mem_openSegment_of_ne_left_right hkz.symm hkw.symm hk')
  rcases ChordPair.disjoint_pairing a b c d (independent_directions ha hb hc hab hac hbc) with h | h
  · exact Or.inl (close ha hb hc hd hab hac had hbc hbd hcd h)
  · exact Or.inr (close ha hd hc hb had hac hab hcd.symm hbd.symm hbc.symm h)

end SphereChords

#print axioms SphereChords.disjoint_pairing
#print axioms SphereChords.chord_intersection_subsingleton

end

-- ArcSplice
section

namespace ArcSplice

open Function Set unitInterval

variable {X : Type*} [TopologicalSpace X]

theorem subpath_injective {a b : X} (p : Path a b) (hp : Injective p)
    {s t : I} (hst : s ≠ t) : Injective (p.subpath s t) := by
  intro u v h
  have he := congrArg Subtype.val (hp h)
  change ((Icc.convexComb s t u : I) : ℝ) = ((Icc.convexComb s t v : I) : ℝ) at he
  rw [Icc.coe_convexComb, Icc.coe_convexComb] at he
  change (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) =
    (1 - (v : ℝ)) * (s : ℝ) + (v : ℝ) * (t : ℝ) at he
  have hzero : ((u : ℝ) - v) * ((t : ℝ) - s) = 0 := by
    calc
      _ = ((1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)) -
        ((1 - (v : ℝ)) * (s : ℝ) + (v : ℝ) * (t : ℝ)) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
    (sub_ne_zero.mpr (fun h => hst (Subtype.ext h.symm)))))

/-- Joining injective arcs is injective when their only common point is
the joining endpoint. -/
theorem trans_injective {a b c : X} (p : Path a b) (q : Path b c)
    (hp : Injective p) (hq : Injective q)
    (hjoin : ∀ x ∈ range p, x ∈ range q → x = b) : Injective (p.trans q) := by
  have ordered (s t : I) (hst : s ≤ t) (h : (p.trans q) s = (p.trans q) t) : s = t := by
    rw [Path.trans_apply, Path.trans_apply] at h
    split_ifs at h with hs ht ht
    · exact Subtype.ext (by linarith [congrArg Subtype.val (hp h)])
    · exfalso
      let u : I := ⟨2 * s, (mul_pos_mem_iff zero_lt_two).2 ⟨s.property.1, hs⟩⟩
      let v : I := ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.property.2⟩⟩
      have hx : p u = b := hjoin _ (mem_range_self u) ⟨v, h.symm⟩
      have hqv : v = 0 := hq (h.symm.trans (hx.trans q.source.symm))
      have hh := congrArg Subtype.val hqv
      change 2 * (t : ℝ) - 1 = 0 at hh
      linarith
    · have hst' : (s : ℝ) ≤ (t : ℝ) := hst
      exact False.elim (hs (hst'.trans ht))
    · exact Subtype.ext (by linarith [congrArg Subtype.val (hq h)])
  intro s t hh
  rcases le_total s t with h | h
  · exact ordered s t h hh
  · exact (ordered t s h hh.symm).symm

/-- Two injective paths with intersecting ranges contain an injective path
from the first source to the second target, provided those differ. -/
theorem exists_injective_splice [T2Space X] {a b c d : X}
    (p : Path a b) (q : Path c d) (hp : Injective p) (hq : Injective q)
    (had : a ≠ d) (hmeet : (range p ∩ range q).Nonempty) :
    ∃ r : Path a d, Injective r ∧ range r ⊆ range p ∪ range q := by
  let contacts := p ⁻¹' range q
  have hcompact : IsCompact contacts :=
    ((isCompact_range q.continuous).isClosed.preimage p.continuous).isCompact
  obtain ⟨x, ⟨t, rfl⟩, hx⟩ := hmeet
  obtain ⟨s, hs⟩ := hcompact.exists_isLeast ⟨t, hx⟩
  obtain ⟨u, hu⟩ := hs.1
  let l := (p.subpath 0 s).cast p.source.symm rfl
  let r := (q.subpath u 1).cast hu.symm q.target.symm
  have hlrange : range l = p '' Icc 0 s := by
    rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ s.property.1]
  have hrrange : range r = q '' Icc u 1 := by
    rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ u.property.2]
  have hlsub : range l ⊆ range p := hlrange.symm ▸ image_subset_range _ _
  have hrsub : range r ⊆ range q := hrrange.symm ▸ image_subset_range _ _
  by_cases h₀ : s = 0
  · have hae : a = p s := by rw [h₀, p.source]
    have h₁ : u ≠ 1 := fun h => had (hae.trans (hu.symm.trans (h ▸ q.target)))
    let z := r.cast hae rfl
    refine ⟨z, ?_, ?_⟩
    · change Injective (q.subpath u 1)
      exact subpath_injective q hq h₁
    · exact hrsub.trans subset_union_right
  · have hl : Injective l := subpath_injective p hp (Ne.symm h₀)
    by_cases h₁ : u = 1
    · have hde : d = p s := q.target.symm.trans (h₁ ▸ hu)
      exact ⟨l.cast rfl hde, hl, hlsub.trans subset_union_left⟩
    · have hr : Injective r := subpath_injective q hq h₁
      refine ⟨l.trans r, trans_injective l r hl hr ?_, ?_⟩
      · intro w hw hw'
        obtain ⟨z, hz, rfl⟩ := hlrange ▸ hw
        have hzs := hs.2 (show z ∈ contacts from hrsub hw')
        rw [hzs.antisymm hz.2]
      · rw [Path.trans_range]
        exact union_subset_union hlsub hrsub

/-- Two outside arcs and a bridge contain an injective route. When the
outside arcs already meet, that route can be chosen entirely outside. -/
theorem splice_bridge [T2Space X] {a b c d : X}
    (p : Path a b) (bridge : Path b c) (q : Path c d)
    (hp : Injective p) (hbridge : Injective bridge) (hq : Injective q)
    (had : a ≠ d)
    (hleft : ∀ x ∈ range p, x ∈ range bridge → x = b)
    (hright : ∀ x ∈ range bridge, x ∈ range q → x = c) :
    ∃ r : Path a d, Injective r ∧ range r ⊆ (range p ∪ range bridge) ∪ range q := by
  by_cases h : Disjoint (range p) (range q)
  · refine ⟨(p.trans bridge).trans q,
      trans_injective _ _ (trans_injective p bridge hp hbridge hleft) hq ?_, ?_⟩
    · intro x hx hy
      rw [Path.trans_range] at hx
      rcases hx with hx | hx
      · exact False.elim (Set.disjoint_left.mp h hx hy)
      · exact hright x hx hy
    · simp [Path.trans_range]
  · obtain ⟨r, hr, hsub⟩ :=
      exists_injective_splice p q hp hq had (Set.not_disjoint_iff_nonempty_inter.mp h)
    exact ⟨r, hr, hsub.trans (Set.union_subset_union Set.subset_union_left le_rfl)⟩

end ArcSplice

#print axioms ArcSplice.exists_injective_splice
#print axioms ArcSplice.splice_bridge

end

-- ChordRoute
section

namespace ChordRoute

open Function Metric Set

/-- Two injective exterior pieces can be joined through a chord, with
range contained in those three pieces. Only the two designated endpoints
of the exterior pieces may lie on the disk. -/
theorem exists_injective_route {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b d e c : X} {r : ℝ} (p : Path a b) (q : Path d e)
    (hp : Injective p) (hq : Injective q) (hae : a ≠ e)
    (hb : b ∈ sphere c r) (hd : d ∈ sphere c r) (hbd : b ≠ d)
    (houtp : ∀ x ∈ range p, x ∈ closedBall c r → x = b)
    (houtq : ∀ x ∈ range q, x ∈ closedBall c r → x = d) :
    ∃ route : Path a e, Injective route ∧ range route ⊆ (range p ∪ segment ℝ b d) ∪ range q := by
  let chord := Path.segment b d
  have hc : range chord ⊆ closedBall c r := by
    change range (Path.segment b d) ⊆ _
    rw [Path.range_segment]
    exact (convex_closedBall c r).segment_subset (sphere_subset_closedBall hb)
      (sphere_subset_closedBall hd)
  have hl (x : X) (hx : x ∈ range p) (hx' : x ∈ range chord) : x = b := houtp x hx (hc hx')
  have hr (x : X) (hx : x ∈ range chord) (hx' : x ∈ range q) : x = d := houtq x hx' (hc hx)
  obtain ⟨route, hroute, hsub⟩ :=
    ArcSplice.splice_bridge p chord q hp (Path.segment_injective_of_ne hbd) hq hae hl hr
  refine ⟨route, hroute, ?_⟩
  simpa only [chord, Path.range_segment] using hsub

end ChordRoute

#print axioms ChordRoute.exists_injective_route

end

-- ArcDiskReroute
section

namespace ArcDiskReroute

open Function Metric Set

/-- Reroute a finite family by permuting the prefixes of arcs that meet the
isolated point. The permutation must preserve the initial vertex. Outside
the disk each new arc is contained in the assigned prefix and its old
suffix. Inside the disk it is contained in its designated chord. -/
theorem exists_rerouted_family {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (src dst : I → X) (old : (i : I) → Path (src i) (dst i))
    (hinj : ∀ i, Injective (old i)) (hends : ∀ i, src i ≠ dst i)
    (center : X) (radius : ℝ)
    (permute : Equiv.Perm I) (hsrc : ∀ i, src (permute i) = src i)
    (hperm : ∀ i, center ∈ range (old i) → center ∈ range (old (permute i)))
    (havoid : ∀ i, center ∉ range (old i) → Disjoint (closedBall center radius) (range (old i)))
    (left right : {i : I // center ∈ range (old i)} → unitInterval)
    (hcut : ∀ i, 0 < left i ∧ left i < right i ∧ right i < 1 ∧
      dist (old i.val (left i)) center = radius ∧ dist (old i.val (right i)) center = radius ∧
      (∀ t < left i, radius < dist (old i.val t) center) ∧
      (∀ t > right i, radius < dist (old i.val t) center))
    (hmark : Injective (fun i : {i : I // center ∈ range (old i)} × Bool =>
      old i.1.val (if i.2 then right i.1 else left i.1))) :
    ∃ (new : (i : I) → Path (src i) (dst i)) (pre post middle : I → Set X),
      (∀ i, Injective (new i)) ∧
      (∀ i, Disjoint (pre i) (post i) ∧ (pre i ∪ post i ⊆ range (old i)) ∧ dst i ∉ pre i) ∧
      (∀ i, range (new i) ⊆ (pre (permute i) ∪ middle i) ∪ post i) ∧
      (∀ i, middle i ⊆ closedBall center radius ∧ range (new i) ∩ closedBall center radius ⊆ middle i) ∧
      (∀ i, (∀ h : center ∈ range (old i),
        middle i = segment ℝ (old (permute i) (left ⟨permute i, hperm i h⟩))
          (old i (right ⟨i, h⟩))) ∧
        (center ∉ range (old i) → middle i = ∅ ∧ new i = old i)) := by
  classical
  let M := {i : I // center ∈ range (old i)}
  let pre (i : I) : Set X := if h : center ∈ range (old i) then
    old i '' Icc 0 (left ⟨i, h⟩) else ∅
  let post (i : I) : Set X := if h : center ∈ range (old i) then
    old i '' Icc (right ⟨i, h⟩) 1 else range (old i)
  let middle (i : I) : Set X := if h : center ∈ range (old i) then
    segment ℝ (old (permute i) (left ⟨permute i, hperm i h⟩)) (old i (right ⟨i, h⟩)) else ∅
  have one (i : I) : ∃ new : Path (src i) (dst i), Injective new ∧
      range new ⊆ (pre (permute i) ∪ middle i) ∪ post i ∧
      middle i ⊆ closedBall center radius ∧ range new ∩ closedBall center radius ⊆ middle i ∧
      (center ∉ range (old i) → new = old i) := by
    by_cases h : center ∈ range (old i)
    · let j : M := ⟨permute i, hperm i h⟩
      let k : M := ⟨i, h⟩
      let first := (old j.val (left j))
      let last := (old k.val (right k))
      let p : Path (src i) first := ((old j.val).subpath 0 (left j)).cast
        ((hsrc i).symm.trans (old j.val).source.symm) rfl
      let q : Path last (dst i) := ((old k.val).subpath (right k) 1).cast rfl
        (old k.val).target.symm
      have hp : Injective p := ArcSplice.subpath_injective _ (hinj j.val) (hcut j).1.ne
      have hq : Injective q := ArcSplice.subpath_injective _ (hinj k.val) (hcut k).2.2.1.ne
      have hf : first ∈ sphere center radius := (hcut j).2.2.2.1
      have hl : last ∈ sphere center radius := (hcut k).2.2.2.2.1
      have hfl : first ≠ last := by
        intro he
        have hpq : (j, false) = (k, true) := hmark he
        exact Bool.noConfusion (congrArg Prod.snd hpq)
      have prange : range p = old j.val '' Icc 0 (left j) := by
        rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (left j).property.1]
      have qrange : range q = old k.val '' Icc (right k) 1 := by
        rw [Path.cast_coe, Path.range_subpath_of_le _ _ _ (right k).property.2]
      have houtp (x : X) (hx : x ∈ range p) (hball : x ∈ closedBall center radius) : x = first := by
        obtain ⟨t, ht, rfl⟩ := prange ▸ hx
        have hn := not_lt_of_ge (mem_closedBall.mp hball)
        have hle : left j ≤ t := le_of_not_gt (fun hlt => hn ((hcut j).2.2.2.2.2.1 t hlt))
        rw [ht.2.antisymm hle]
      have houtq (x : X) (hx : x ∈ range q) (hball : x ∈ closedBall center radius) : x = last := by
        obtain ⟨t, ht, rfl⟩ := qrange ▸ hx
        have hn := not_lt_of_ge (mem_closedBall.mp hball)
        have hle : t ≤ right k := le_of_not_gt (fun hlt => hn ((hcut k).2.2.2.2.2.2 t hlt))
        exact congrArg (old k.val) (hle.antisymm ht.1)
      obtain ⟨new, hn, hsub⟩ :=
        ChordRoute.exists_injective_route p q hp hq (hends i) hf hl hfl houtp houtq
      have hpre : pre (permute i) = range p := by
        rw [prange]
        exact dif_pos (hperm i h)
      have hpost : post i = range q := by
        rw [qrange]
        exact dif_pos h
      have hmid : middle i = segment ℝ first last := dif_pos h
      refine ⟨new, hn, ?_, ?_, ?_, fun hnot => False.elim (hnot h)⟩
      · rwa [hpre, hpost, hmid]
      · rw [hmid]
        exact (convex_closedBall center radius).segment_subset (sphere_subset_closedBall hf)
          (sphere_subset_closedBall hl)
      · intro x hx
        rw [hmid]
        rcases hsub hx.1 with (hp' | hm) | hq'
        · rw [houtp x hp' hx.2]
          exact left_mem_segment ℝ _ _
        · exact hm
        · rw [houtq x hq' hx.2]
          exact right_mem_segment ℝ _ _
    · refine ⟨old i, hinj i, ?_, ?_, ?_, fun _ => rfl⟩
      · rw [show post i = range (old i) from dif_neg h]
        exact subset_union_right
      · rw [show middle i = ∅ from dif_neg h]
        exact empty_subset _
      · intro x hx
        exact False.elim (Set.disjoint_left.mp (havoid i h) hx.2 hx.1)
  choose new hn using one
  refine ⟨new, pre, post, middle, fun i => (hn i).1, ?_, fun i => (hn i).2.1,
    fun i => ⟨(hn i).2.2.1, (hn i).2.2.2.1⟩, ?_⟩
  · intro i
    by_cases h : center ∈ range (old i)
    · simp only [pre, post, dif_pos h]
      refine ⟨Set.disjoint_left.mpr ?_,
        union_subset (image_subset_range _ _) (image_subset_range _ _), ?_⟩
      · rintro x ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
        have hEq : v = u := hinj i he
        exact (hcut ⟨i, h⟩).2.1.not_ge ((hEq ▸ hv.1).trans hu.2)
      · rintro ⟨t, ht, he⟩
        have ht1 : t = 1 := hinj i (he.trans (old i).target.symm)
        exact ((hcut ⟨i, h⟩).2.1.trans (hcut ⟨i, h⟩).2.2.1).not_ge (ht1 ▸ ht.2)
    · rw [show pre i = ∅ from dif_neg h, show post i = range (old i) from dif_neg h]
      simp
  · intro i
    exact ⟨fun h => dif_pos h, fun h => ⟨dif_neg h, (hn i).2.2.2.2 h⟩⟩

end ArcDiskReroute

#print axioms ArcDiskReroute.exists_rerouted_family

end

-- CrossingCountTransport
section

namespace CrossingCountTransport

open Function

/-- If each new crossing can be charged injectively to an old one and the
selected old crossing is omitted, the count strictly falls. -/
theorem card_lt_of_charge {C D : Type*} [DecidableEq D]
    (new : Finset C) (old : Finset D) (removed : D) (hremoved : removed ∈ old)
    (charge : C → D) (hcharge : ∀ c ∈ new, charge c ∈ old)
    (hinj : Set.InjOn charge new) (hskip : ∀ c ∈ new, charge c ≠ removed) :
    new.card < old.card := by
  have hcard : new.card ≤ (old.erase removed).card := by
    apply Finset.card_le_card_of_injOn charge _ hinj
    intro c hc
    exact Finset.mem_erase.mpr ⟨hskip c hc, hcharge c hc⟩
  exact hcard.trans_lt (Finset.card_erase_lt_of_mem hremoved)

/-- Charges from points outside an isolating disk preserve the location,
while charges inside the disk all go to the selected old location.
Injectivity on each group gives injectivity of the combined charge. -/
theorem injOn_separate_point {P Q : Type*} {C : Set (P × Q)} (inside : P → Prop)
    (center : P) (hc : inside center) (charge : P × Q → P × Q)
    (houter : ∀ c ∈ C, ¬ inside c.1 → (charge c).1 = c.1)
    (hinner : ∀ c ∈ C, inside c.1 → (charge c).1 = center)
    (hi : Set.InjOn charge {c ∈ C | inside c.1})
    (ho : Set.InjOn charge {c ∈ C | ¬ inside c.1}) :
    Set.InjOn charge C := by
  intro u hu v hv he
  have h := congrArg Prod.fst he
  by_cases hu' : inside u.1 <;> by_cases hv' : inside v.1
  · exact hi ⟨hu, hu'⟩ ⟨hv, hv'⟩ he
  · rw [hinner u hu hu', houter v hv hv'] at h
    exact False.elim (hv' (h ▸ hc))
  · rw [houter u hu hu', hinner v hv hv'] at h
    exact False.elim (hu' (h.symm ▸ hc))
  · exact ho ⟨hu, hu'⟩ ⟨hv, hv'⟩ he

/-- At an exterior point, each new edge can be charged to the old edge
providing its prefix or suffix. The charge is injective because an old
edge has disjoint prefix and suffix and each prefix is used only once. -/
theorem exists_outside_charge {P E : Type*} (p : P) (permute : Equiv.Perm E)
    (pre post new : E → Set P) (hcut : ∀ e, Disjoint (pre e) (post e))
    (hsupport : ∀ e, p ∈ new e → p ∈ pre (permute e) ∨ p ∈ post e) :
    ∃ assign : E → E, Set.InjOn assign {e | p ∈ new e} ∧
      ∀ e, p ∈ new e → p ∈ pre (assign e) ∨ p ∈ post (assign e) := by
  classical
  let assign (e : E) := if p ∈ pre (permute e) then permute e else e
  refine ⟨assign, ?_, ?_⟩
  · intro e he f hf h
    change (if p ∈ pre (permute e) then permute e else e) =
      (if p ∈ pre (permute f) then permute f else f) at h
    split_ifs at h with hl hr hr
    · exact permute.injective h
    · exact False.elim (Set.disjoint_left.mp (hcut f) (h ▸ hl)
        ((hsupport f hf).resolve_left hr))
    · exact False.elim (Set.disjoint_left.mp (hcut e) (h.symm ▸ hr)
        ((hsupport e he).resolve_left hl))
    · exact h
  · intro e he
    by_cases h : p ∈ pre (permute e)
    · exact Or.inl (by simpa only [assign, if_pos h])
    · exact Or.inr (by simpa only [assign, if_neg h] using (hsupport e he).resolve_left h)

end CrossingCountTransport

#print axioms CrossingCountTransport.card_lt_of_charge
#print axioms CrossingCountTransport.injOn_separate_point
#print axioms CrossingCountTransport.exists_outside_charge

end

-- ArcCrossingCount
section

namespace ArcCrossingCount

open Function Set

variable {X E : Type*}

def crossings (vertices : Set X) (arcs : E → Set X) : Set (X × Sym2 E) :=
  {z | z.1 ∉ vertices ∧ ¬ z.2.IsDiag ∧ ∀ e ∈ z.2, z.1 ∈ arcs e}

theorem mem_crossings {vertices : Set X} {arcs : E → Set X} {p : X} {e f : E} :
    (p, s(e, f)) ∈ crossings vertices arcs ↔ p ∉ vertices ∧ e ≠ f ∧ p ∈ arcs e ∧ p ∈ arcs f := by
  constructor
  · intro h
    exact ⟨h.1, fun he => h.2.1 (Sym2.mk_isDiag_iff.mpr he),
      h.2.2 _ (Sym2.mem_iff.mpr (Or.inl rfl)), h.2.2 _ (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · rintro ⟨hv, hne, he, hf⟩
    refine ⟨hv, fun hd => hne (Sym2.mk_isDiag_iff.mp hd), ?_⟩
    intro g hg
    rcases Sym2.mem_iff.mp hg with rfl | rfl
    · exact he
    · exact hf

theorem finite_crossings [Finite E] (vertices : Set X) (arcs : E → Set X)
    (hfinite : ∀ i j, i ≠ j → (arcs i ∩ arcs j).Finite) :
    (crossings vertices arcs).Finite := by
  classical
  let T (a : E × E) : Set (X × Sym2 E) :=
    if a.1 = a.2 then ∅ else (fun p => (p, s(a.1,a.2))) '' (arcs a.1 ∩ arcs a.2)
  have ht (a : E × E) : (T a).Finite := by
    by_cases h : a.1 = a.2
    · simp [T, h]
    · simpa only [T, if_neg h] using (hfinite _ _ h).image (fun p => (p, s(a.1,a.2)))
  refine (finite_iUnion ht).subset ?_
  rintro ⟨p, z⟩
  induction z using Sym2.ind with
  | h e f =>
    intro h
    obtain ⟨_, hne, he, hf⟩ := mem_crossings.mp h
    apply mem_iUnion.mpr
    refine ⟨(e, f), ?_⟩
    simpa only [T, if_neg hne] using
      (show (p, s(e,f)) ∈ (fun q => (q, s(e,f))) '' (arcs e ∩ arcs f) from ⟨p, ⟨he,hf⟩, rfl⟩)

theorem finite_intersections_of_finite_crossings {vertices : Set X} {arcs : E → Set X}
    (hv : vertices.Finite) (hc : (crossings vertices arcs).Finite)
    {e f : E} (hne : e ≠ f) : (arcs e ∩ arcs f).Finite := by
  refine ((hc.image Prod.fst).union hv).subset ?_
  intro p hp
  by_cases h : p ∈ vertices
  · exact Or.inr h
  · exact Or.inl ⟨(p, s(e, f)), mem_crossings.mpr ⟨h, hne, hp.1, hp.2⟩, rfl⟩

/-- Rerouting with separate exterior pieces and one chord per affected edge
strictly decreases the number of crossing pairs. Each interior crossing is
charged to its old pair at the selected point. Exterior crossings preserve
their point and are charged to the old edges that supplied the routes. -/
theorem strict_of_reroute (vertices : Set X) (old new pre post mid : E → Set X)
    (center : X) (inside : Set X) (hc : center ∈ inside) (hcv : center ∉ vertices)
    {e₀ f₀ : E} (hneq : e₀ ≠ f₀) (hce : center ∈ old e₀) (hcf : center ∈ old f₀)
    (permute : Equiv.Perm E)
    (hfinite : (crossings vertices old).Finite)
    (hcut : ∀ e, Disjoint (pre e) (post e) ∧ pre e ∪ post e ⊆ old e)
    (houter : ∀ p ∉ inside, ∀ e, p ∈ new e → p ∈ pre (permute e) ∨ p ∈ post e)
    (hinner : ∀ p ∈ inside, ∀ e, p ∈ new e → p ∈ mid e)
    (hmiddle : ∀ e, (mid e).Nonempty → center ∈ old e)
    (hsingle : ∀ e f, e ≠ f → (mid e ∩ mid f).Subsingleton)
    (hremoved : Disjoint (mid e₀) (mid f₀)) :
    (crossings vertices new).Finite ∧ (crossings vertices new).ncard < (crossings vertices old).ncard := by
  classical
  have hex (p : X) :
      ∃ assign : E → E, p ∉ inside → Set.InjOn assign {e | p ∈ new e} ∧
        ∀ e, p ∈ new e → p ∈ old (assign e) := by
    by_cases h : p ∈ inside
    · exact ⟨id, fun hn => False.elim (hn h)⟩
    · obtain ⟨assign, hi, hm⟩ := CrossingCountTransport.exists_outside_charge p permute pre post
        new (fun e => (hcut e).1) (houter p h)
      exact ⟨assign, fun _ => ⟨hi, fun e he => (hcut (assign e)).2 (hm e he)⟩⟩
  choose assign ha using hex
  let charge (z : X × Sym2 E) : X × Sym2 E :=
    if z.1 ∈ inside then (center, z.2) else (z.1, z.2.map (assign z.1))
  have maps : MapsTo charge (crossings vertices new) (crossings vertices old) := by
    rintro ⟨p, z⟩
    induction z using Sym2.ind with
    | h e f =>
      intro h
      obtain ⟨hpv, hef, he, hf⟩ := mem_crossings.mp h
      by_cases hp : p ∈ inside
      · simp only [charge, if_pos hp]
        exact mem_crossings.mpr ⟨hcv, hef, hmiddle e ⟨p, hinner p hp e he⟩,
          hmiddle f ⟨p, hinner p hp f hf⟩⟩
      · simp only [charge, if_neg hp, Sym2.map_mk]
        exact mem_crossings.mpr ⟨hpv, fun hh => hef ((ha p hp).1 he hf hh),
          (ha p hp).2 e he, (ha p hp).2 f hf⟩
  have inside_inj : InjOn charge {z ∈ crossings vertices new | z.1 ∈ inside} := by
    rintro ⟨p, z⟩ ⟨hp, hpi⟩ ⟨q, w⟩ ⟨hq, hqi⟩ hh
    have hz : z = w := by
      simpa only [charge, if_pos hpi, if_pos hqi] using congrArg Prod.snd hh
    subst w
    induction z using Sym2.ind with
    | h e f =>
      obtain ⟨_, hef, hpe, hpf⟩ := mem_crossings.mp hp
      obtain ⟨_, _, hqe, hqf⟩ := mem_crossings.mp hq
      have heq := hsingle e f hef ⟨hinner p hpi e hpe, hinner p hpi f hpf⟩
        ⟨hinner q hqi e hqe, hinner q hqi f hqf⟩
      exact Prod.ext heq rfl
  have outside_inj : InjOn charge {z ∈ crossings vertices new | z.1 ∉ inside} := by
    rintro ⟨p, z⟩ ⟨hp, hpi⟩ ⟨q, w⟩ ⟨hq, hqi⟩ hh
    have hpos : p = q := by
      simpa only [charge, if_neg hpi, if_neg hqi] using congrArg Prod.fst hh
    subst q
    refine Prod.ext (show (p, z).1 = (p, w).1 from rfl) ?_
    change z = w
    induction z, w using Sym2.inductionOn₂ with
    | hf e f g j =>
      obtain ⟨_, _, he, hf⟩ := mem_crossings.mp hp
      obtain ⟨_, _, hg, hj⟩ := mem_crossings.mp hq
      have hs : s(assign p e, assign p f) = s(assign p g, assign p j) := by
        simpa only [charge, if_neg hpi, Sym2.map_mk] using congrArg Prod.snd hh
      rcases Sym2.eq_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨(ha p hpi).1 he hg h₁, (ha p hpi).1 hf hj h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨(ha p hpi).1 he hj h₁, (ha p hpi).1 hf hg h₂⟩)
  have hi : InjOn charge (crossings vertices new) :=
    CrossingCountTransport.injOn_separate_point (· ∈ inside) center hc charge
      (fun z _ hz => by simp [charge, hz]) (fun z _ hz => by simp [charge, hz])
      inside_inj outside_inj
  have hskip (z : X × Sym2 E) (hz : z ∈ crossings vertices new) :
      charge z ≠ (center, s(e₀,f₀)) := by
    intro h
    by_cases hz' : z.1 ∈ inside
    · have hpair : z.2 = s(e₀,f₀) := by simpa [charge, hz'] using congrArg Prod.snd h
      have he : z.1 ∈ new e₀ := hz.2.2 _ (hpair.symm ▸ Sym2.mem_iff.mpr (Or.inl rfl))
      have hf : z.1 ∈ new f₀ := hz.2.2 _ (hpair.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl))
      exact Set.disjoint_left.mp hremoved (hinner _ hz' _ he) (hinner _ hz' _ hf)
    · have heq : z.1 = center := by simpa [charge, hz'] using congrArg Prod.fst h
      exact hz' (heq.symm ▸ hc)
  have hnew := Set.Finite.of_injOn maps hi hfinite
  refine ⟨hnew, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hnew, Set.ncard_eq_toFinset_card _ hfinite]
  refine CrossingCountTransport.card_lt_of_charge _ _ (center, s(e₀,f₀))
    (hfinite.mem_toFinset.mpr (mem_crossings.mpr ⟨hcv, hneq, hce, hcf⟩)) charge ?_ ?_ ?_
  · exact fun z hz => hfinite.mem_toFinset.mpr (maps (hnew.mem_toFinset.mp hz))
  · exact fun _ hz _ hw h => hi (hnew.mem_toFinset.mp hz) (hnew.mem_toFinset.mp hw) h
  · exact fun z hz => hskip z (hnew.mem_toFinset.mp hz)

end ArcCrossingCount

#print axioms ArcCrossingCount.strict_of_reroute

end

-- ArcCrossingReduction
section

namespace ArcCrossingReduction

open ArcCrossingCount Function Metric Set EuclideanGeometry

/-- Adjacent arcs can be rerouted so their selected crossing disappears
and the overall number of crossings strictly decreases. -/
theorem remove_one {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Finite E]
    (vertices : Set X) (hvfinite : vertices.Finite)
    (src dst : E → X) (old : (e : E) → Path (src e) (dst e))
    (hinj : ∀ e, Injective (old e)) (hends : ∀ e, src e ≠ dst e)
    (hvertices : ∀ e, src e ∈ vertices ∧ dst e ∈ vertices)
    (havoidvertex : ∀ e x, x ∈ vertices → x ∈ range (old e) → x = src e ∨ x = dst e)
    (hfinite : ∀ e f, e ≠ f → (range (old e) ∩ range (old f)).Finite)
    (center : X) (hcv : center ∉ vertices) {e₀ f₀ : E}
    (hneq : e₀ ≠ f₀) (hsrc : src e₀ = src f₀)
    (hce : center ∈ range (old e₀)) (hcf : center ∈ range (old f₀)) :
    ∃ new : (e : E) → Path (src e) (dst e),
      (∀ e, Injective (new e)) ∧
      (∀ e x, x ∈ vertices → x ∈ range (new e) → x = src e ∨ x = dst e) ∧
      (∀ e f, e ≠ f → (range (new e) ∩ range (new f)).Finite) ∧
      (crossings vertices (fun e => range (new e))).ncard <
        (crossings vertices (fun e => range (old e))).ncard := by
  classical
  let C := crossings vertices (fun e => range (old e))
  have hC : C.Finite := finite_crossings vertices _ hfinite
  let markers := Prod.fst '' C ∪ vertices
  have hm : markers.Finite := (hC.image _).union hvfinite
  have hmark (e f : E) (hne : e ≠ f) : range (old e) ∩ range (old f) ⊆ markers := by
    intro x hx
    by_cases h : x ∈ vertices
    · exact Or.inr h
    · exact Or.inl ⟨(x, s(e,f)), mem_crossings.mpr ⟨h, hne, hx.1, hx.2⟩, rfl⟩
  have hends_mark (e : E) : old e 0 ∈ markers \ {center} ∧ old e 1 ∈ markers \ {center} := by
    rw [(old e).source, (old e).target]
    exact ⟨⟨Or.inr (hvertices e).1, fun h => hcv (h ▸ (hvertices e).1)⟩,
      ⟨Or.inr (hvertices e).2, fun h => hcv (h ▸ (hvertices e).2)⟩⟩
  obtain ⟨r, left, right, hr, hball, hmiss, hcut, hmarkers⟩ := ArcDiskCuts.exists_cuts
    center (fun e => old e) (fun e => (old e).continuous) hinj markers hm hmark hends_mark
  let s : Sphere X := ⟨center, r⟩
  let M := {e : E // center ∈ range (old e)}
  let first (e : M) := old e.val (left e)
  let last (e : M) := old e.val (right e)
  have sf (i : M) : first i ∈ s := (hcut i).2.2.2.1
  have sl (i : M) : last i ∈ s := (hcut i).2.2.2.2.1
  have first_ne_last (i j : M) : first i ≠ last j := by
    intro he
    have hh : (i, false) = (j, true) := hmarkers he
    exact Bool.noConfusion (congrArg Prod.snd hh)
  have first_inj : Injective first := fun i j he =>
    congrArg Prod.fst (hmarkers (show first i = first j from he) :
      (i, false) = (j, false))
  have last_inj : Injective last := fun i j he =>
    congrArg Prod.fst (hmarkers (show last i = last j from he) :
      (i, true) = (j, true))
  let e : M := ⟨e₀, hce⟩
  let f : M := ⟨f₀, hcf⟩
  have hef : e ≠ f := fun he => hneq (congrArg Subtype.val he)
  let chord (σ : Equiv.Perm E)
      (hs : ∀ j, center ∈ range (old j) → center ∈ range (old (σ j))) (i : M) :=
    segment ℝ (first ⟨σ i.val, hs i.val i.property⟩) (last i)
  have hchoice : ∃ (σ : Equiv.Perm E) (hs : ∀ j, center ∈ range (old j) → center ∈ range (old (σ j))),
      (∀ j, src (σ j) = src j) ∧ Disjoint (chord σ hs e) (chord σ hs f) := by
    rcases SphereChords.disjoint_pairing (sf e) (sl e) (sf f) (sl f)
      (first_ne_last e e) (fun h => hef (first_inj h)) (first_ne_last e f)
      (first_ne_last f e).symm (fun h => hef (last_inj h)) (first_ne_last f f) with h | h
    · exact ⟨Equiv.refl _, fun _ h => h, fun _ => rfl, h⟩
    · let σ := Equiv.swap e₀ f₀
      have hσ (i : E) (hi : center ∈ range (old i)) : center ∈ range (old (σ i)) := by
        by_cases he : i = e₀
        · subst i
          rw [show σ e₀ = f₀ from Equiv.swap_apply_left e₀ f₀]
          exact hcf
        · by_cases hf : i = f₀
          · subst i
            rw [show σ f₀ = e₀ from Equiv.swap_apply_right e₀ f₀]
            exact hce
          · rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne he hf]
            exact hi
      have hsrcσ (i : E) : src (σ i) = src i := by
        by_cases he : i = e₀
        · subst i
          simpa only [σ, Equiv.swap_apply_left] using hsrc.symm
        · by_cases hf : i = f₀
          · subst i
            simpa only [σ, Equiv.swap_apply_right] using hsrc
          · simp only [σ, Equiv.swap_apply_of_ne_of_ne he hf]
      refine ⟨σ, hσ, hsrcσ, ?_⟩
      have hse : (⟨σ e.val, hσ e.val e.property⟩ : M) = f := by
        apply Subtype.ext
        exact Equiv.swap_apply_left e₀ f₀
      have hsf : (⟨σ f.val, hσ f.val f.property⟩ : M) = e := by
        apply Subtype.ext
        exact Equiv.swap_apply_right e₀ f₀
      unfold chord
      rw [hse, hsf]
      exact h.symm
  obtain ⟨σ, hσ, hsrcσ, hpair⟩ := hchoice
  obtain ⟨new, pre, post, mid, hn, hpre, hsup, hinside, hmid⟩ :=
    ArcDiskReroute.exists_rerouted_family src dst old hinj hends center r σ hsrcσ hσ
      hmiss left right hcut hmarkers
  have midEq (i : M) : mid i.val = chord σ hσ i := by
    exact (hmid i.val).1 i.property
  have midEmpty (i : E) (hi : center ∉ range (old i)) : mid i = ∅ := by
    exact ((hmid i).2 hi).1
  have midsingle (i j : E) (hij : i ≠ j) : (mid i ∩ mid j).Subsingleton := by
    by_cases hi : center ∈ range (old i)
    · by_cases hj : center ∈ range (old j)
      · let i' : M := ⟨i, hi⟩
        let j' : M := ⟨j, hj⟩
        rw [show mid i = _ from midEq i', show mid j = _ from midEq j']
        exact SphereChords.chord_intersection_subsingleton (sf _) (sl _) (sf _)
          (first_ne_last _ _) (fun h => hij (σ.injective (congrArg Subtype.val (first_inj h))))
          (first_ne_last _ _).symm
      · simp [midEmpty j hj]
    · simp [midEmpty i hi]
  have hnew_vert (i : E) (x : X) (hx : x ∈ vertices) (hxn : x ∈ range (new i)) :
      x = src i ∨ x = dst i := by
    have hxout : x ∉ closedBall center r := fun hx' =>
      Set.disjoint_left.mp hball hx' ⟨Or.inr hx, fun he => hcv (he ▸ hx)⟩
    rcases hsup i hxn with (hp | hmid') | hq
    · rcases havoidvertex (σ i) x hx ((hpre (σ i)).2.1 (Or.inl hp)) with h | h
      · exact Or.inl (h.trans (hsrcσ i))
      · exact False.elim ((hpre (σ i)).2.2 (h ▸ hp))
    · exact False.elim (hxout ((hinside i).1 hmid'))
    · exact havoidvertex i x hx ((hpre i).2.1 (Or.inr hq))
  have ⟨hnew_cross, hless⟩ := strict_of_reroute vertices (fun i => range (old i))
    (fun i => range (new i)) pre post mid center (closedBall center r)
    (mem_closedBall_self hr.le) hcv hneq hce hcf σ hC
    (fun i => ⟨(hpre i).1, (hpre i).2.1⟩) (by
      intro p hp i hi
      rcases hsup i hi with (h | hm) | h
      · exact Or.inl h
      · exact False.elim (hp ((hinside i).1 hm))
      · exact Or.inr h)
    (fun p hp i hi => (hinside i).2 ⟨hi, hp⟩)
    (fun i hi => by
      by_contra hn
      rw [midEmpty i hn] at hi
      exact hi.ne_empty rfl) midsingle
    (by simpa only [← midEq e, ← midEq f] using hpair)
  exact ⟨new, hn, hnew_vert, fun _ _ he =>
    finite_intersections_of_finite_crossings hvfinite hnew_cross he, hless⟩

end ArcCrossingReduction

#print axioms ArcCrossingReduction.remove_one

end
