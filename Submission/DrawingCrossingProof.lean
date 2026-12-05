import Submission.IncidenceProof
import Submission.CrossingGeometry

-- DrawingGridModel
section

noncomputable section

namespace DrawingGridModel

open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter
open GridApproximation CrossingDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def endVertices (t : Finset V) (E : Finset (Sym2 V))
    (hends : ∀ e ∈ E, e.toFinset ⊆ t) (e : E) : t × t :=
  (⟨e.val.out.1, hends _ e.property (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _))⟩,
   ⟨e.val.out.2, hends _ e.property (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem _))⟩)

/-- The selected crossing-free subdrawing has a finite grid model with one
connected region per retained vertex and one connector per retained edge. -/
theorem exists_grid_model (D : GraphDrawing G) (t : Finset V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) :
    let ends := endVertices t E hends
    ∃ B : t → Set GridPoint, ∃ C : E → Set GridPoint,
      (∀ v, (B v).Finite ∧ (grid.induce (B v)).Connected) ∧
      (∀ e, (C e).Finite ∧ (grid.induce (C e)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ e f, e ≠ f → Disjoint (C e) (C f)) ∧
      (∀ v e, v ≠ (ends e).1 → v ≠ (ends e).2 → Disjoint (B v) (C e)) ∧
      (∀ e, (B (ends e).1 ∩ C e).Nonempty ∧ (B (ends e).2 ∩ C e).Nonempty) := by
  classical
  intro ends
  have edgeEq (e : E) : s(e.val.out.1, e.val.out.2) = e.val := e.val.out_eq
  have hadj (e : E) : G.Adj e.val.out.1 e.val.out.2 := by
    change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
    rw [edgeEq]
    exact SimpleGraph.mem_edgeFinset.mp (hE e.property)
  let pos : t → Plane := D.vertexMap ∘ Subtype.val
  let arc (e : E) : Path (pos (ends e).1) (pos (ends e).2) := D.edgeArc (hadj e)
  apply ArcGridModel.exists_grid_model ends pos arc
    (D.vertexMap_injective.comp Subtype.val_injective) (fun e => D.no_self_cross _ _ (hadj e))
  · intro e s v heq
    have hv : v.val = e.val.out.1 ∨ v.val = e.val.out.2 := by
      by_contra! hne
      exact D.no_vertex_on_edge _ _ _ (hadj e) hne.1 hne.2 ⟨s, heq⟩
    have hinj := D.no_self_cross _ _ (hadj e)
    rcases hv with hv | hv
    · have hleft : v = (ends e).1 := Subtype.ext hv
      exact Or.inl ⟨hinj (heq.trans ((congrArg pos hleft).trans (arc e).source.symm)), hleft.symm⟩
    · have hright : v = (ends e).2 := Subtype.ext hv
      exact Or.inr ⟨hinj (heq.trans ((congrArg pos hright).trans (arc e).target.symm)), hright.symm⟩
  · intro e f hef s r heq
    have he : s(e.val.out.1, e.val.out.2) ∈ E := by rw [edgeEq]; exact e.property
    have hf : s(f.val.out.1, f.val.out.2) ∈ E := by rw [edgeEq]; exact f.property
    have hne : s(e.val.out.1, e.val.out.2) ≠ s(f.val.out.1, f.val.out.2) := by
      rw [edgeEq, edgeEq]
      exact fun he => hef (Subtype.ext he)
    obtain ⟨v, hve, _, hv⟩ := common_endpoint_of_intersection D hfree (hadj e) (hadj f)
      he hf hne ⟨s, rfl⟩ ⟨r, heq.symm⟩
    have hvt : v ∈ t := hends e.val e.property (Sym2.mem_toFinset.mpr (edgeEq e ▸ hve))
    exact ⟨⟨v, hvt⟩, hv.symm⟩

end DrawingGridModel

#print axioms DrawingGridModel.exists_grid_model
end

end

-- DrawingPlanarBound
section

namespace DrawingPlanarBound

open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter
open DrawingGridModel GridApproximation CrossingDeletion

/-- A crossing-free subdrawing by arbitrary continuous arcs has at most
three times as many edges as vertices. -/
theorem edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : GraphDrawing G) (t : Finset V) (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings, firstEdge x ∉ E ∨ secondEdge x ∉ E) :
    E.card ≤ 3 * t.card := by
  classical
  let ends := endVertices t E hends
  have hsym (e : E) : s((ends e).1.val, (ends e).2.val) = e.val := e.val.out_eq
  have hne (e : E) : (ends e).1 ≠ (ends e).2 := by
    intro he
    have h := G.not_isDiag_of_mem_edgeFinset (hE e.property)
    rw [← hsym e, Sym2.mk_isDiag_iff] at h
    exact h (congrArg Subtype.val he)
  have hparallel (e f : E) : ends e = ends f ∨ ends e = (ends f).swap → e = f := by
    intro h
    apply Subtype.ext
    rw [← hsym e, ← hsym f]
    rcases h with he | he <;> rw [he]
    exact Sym2.eq_swap
  obtain ⟨B, C, hB, hC, hBB, hCC, hBC, hm⟩ := exists_grid_model D t E hE hends hfree
  obtain ⟨S, hS, hSS, first, last, hfl, hinj⟩ :=
    GridBranchSets.exists_branch_sets grid ends hne B C hB hC hBB hCC hBC hm
  simpa only [Fintype.card_coe] using
    IntegerGridBranchBound.edge_bound ends hne hparallel S hS hSS first last hfl hinj

end DrawingPlanarBound

#print axioms DrawingPlanarBound.edge_bound

end

-- DrawingEdgeFamily
section

noncomputable section

namespace DrawingEdgeFamily

open Function Set
open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Edge (G : SimpleGraph V) [DecidableRel G.Adj] := ↥G.edgeFinset

def ofAdj {u v : V} (h : G.Adj u v) : Edge G :=
  ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩

omit [DecidableEq V] in
theorem ofAdj_symm {u v : V} (h : G.Adj u v) : ofAdj h.symm = ofAdj h :=
  Subtype.ext Sym2.eq_swap

abbrev Point := ℝ × ℝ

structure Family {X : Type*} [TopologicalSpace X] (pos : V → X) where
  src : Edge G → V
  dst : Edge G → V
  represents : ∀ e, s(src e, dst e) = e.val
  arc : (e : Edge G) → Path (pos (src e)) (pos (dst e))

variable {X : Type*} [TopologicalSpace X] {pos : V → X}

omit [DecidableEq V] in
theorem Family.adj (F : Family (G := G) pos) (e : Edge G) : G.Adj (F.src e) (F.dst e) := by
  change s(F.src e, F.dst e) ∈ G.edgeSet
  rw [F.represents e]
  exact SimpleGraph.mem_edgeFinset.mp e.property

omit [DecidableEq V] in
theorem Family.orient (F : Family (G := G) pos) {u v : V} (h : G.Adj u v) :
    (F.src (ofAdj h) = u ∧ F.dst (ofAdj h) = v) ∨
    (F.src (ofAdj h) = v ∧ F.dst (ofAdj h) = u) :=
  Sym2.eq_iff.mp (F.represents (ofAdj h))

omit [DecidableEq V] in
theorem Family.ofAdj_adj (F : Family (G := G) pos) (e : Edge G) :
    ofAdj (F.adj e) = e := Subtype.ext (F.represents e)

def Family.arcFor (F : Family (G := G) pos) {u v : V} (h : G.Adj u v) : Path (pos u) (pos v) :=
  if he : F.src (ofAdj h) = u then
    (F.arc (ofAdj h)).cast (congrArg pos he.symm)
      (congrArg pos ((F.orient h).resolve_right (fun k => h.ne (he.symm.trans k.1))).2.symm)
  else
    (F.arc (ofAdj h)).symm.cast (congrArg pos ((F.orient h).resolve_left (fun k => he k.1)).2.symm)
      (congrArg pos ((F.orient h).resolve_left (fun k => he k.1)).1.symm)

theorem Family.range_arcFor (F : Family (G := G) pos) {u v : V} (h : G.Adj u v) :
    range (F.arcFor h) = range (F.arc (ofAdj h)) := by
  unfold arcFor
  split_ifs
  · rw [Path.cast_coe]
  · rw [Path.cast_coe, Path.symm_range]

theorem Family.injective_arcFor (F : Family (G := G) pos) (hi : ∀ e, Injective (F.arc e))
    {u v : V} (h : G.Adj u v) : Injective (F.arcFor h) := by
  unfold arcFor
  split_ifs
  · exact hi _
  · exact (hi _).comp unitInterval.symm_involutive.injective

private def pickEnds (v : V) (e : Edge G) : V × V :=
  if e.val.out.2 = v then e.val.out.swap else e.val.out

private theorem pickEnds_represents (v : V) (e : Edge G) :
    s((pickEnds v e).1, (pickEnds v e).2) = e.val := by
  unfold pickEnds
  split_ifs
  · exact Sym2.eq_swap.trans e.val.out_eq
  · exact e.val.out_eq

def fromDrawing (D : GraphDrawing G) (v : V) : Family (G := G) D.vertexMap where
  src := fun e => (pickEnds v e).1
  dst := fun e => (pickEnds v e).2
  represents := pickEnds_represents v
  arc e := D.edgeArc (show G.Adj (pickEnds v e).1 (pickEnds v e).2 by
    change s((pickEnds v e).1, (pickEnds v e).2) ∈ G.edgeSet
    rw [pickEnds_represents]
    exact SimpleGraph.mem_edgeFinset.mp e.property)

theorem fromDrawing_src (D : GraphDrawing G) {v : V} (e : Edge G) (hv : v ∈ e.val) :
    (fromDrawing D v).src e = v := by
  change (pickEnds v e).1 = v
  have he := Sym2.mem_iff.mp (e.val.out_eq.symm ▸ hv)
  unfold pickEnds
  split_ifs with h
  · exact h
  · exact (he.resolve_right fun he => h he.symm).symm

private theorem fromDrawing_range_of_edge (D : GraphDrawing G) (v : V) (e : Edge G)
    {u w : V} (h : G.Adj u w) (he : e.val = s(u,w)) :
    range ((fromDrawing D v).arc e) = range (D.edgeArc h) := by
  let F := fromDrawing D v
  have hF : F.arc e = D.edgeArc (F.adj e) := rfl
  change range (F.arc e) = _
  rw [hF]
  rcases Sym2.eq_iff.mp ((F.represents e).trans he) with ⟨hu, hw⟩ | ⟨hw, hu⟩
  · subst u
    subst w
    rfl
  · subst u
    subst w
    exact D.no_double_edge _ _ _

theorem fromDrawing_range (D : GraphDrawing G) (v : V) {u w : V} (h : G.Adj u w) :
    range ((fromDrawing D v).arc (ofAdj h)) = range (D.edgeArc h) :=
  fromDrawing_range_of_edge D v (ofAdj h) h rfl

theorem fromDrawing_arc (D : GraphDrawing G) (v : V) (e : Edge G) :
    (fromDrawing D v).arc e = D.edgeArc ((fromDrawing D v).adj e) := rfl

def Family.map {Y : Type*} [TopologicalSpace Y] (F : Family (G := G) pos) (f : X → Y)
    (hf : Continuous f) : Family (G := G) (f ∘ pos) where
  src := F.src
  dst := F.dst
  represents := F.represents
  arc e := (F.arc e).map hf

omit [DecidableEq V] in
theorem Family.range_map {Y : Type*} [TopologicalSpace Y] (F : Family (G := G) pos) (f : X → Y)
    (hf : Continuous f) (e : Edge G) : range ((F.map f hf).arc e) = f '' range (F.arc e) := by
  change range (f ∘ (F.arc e)) = _
  exact Set.range_comp f (F.arc e)

end DrawingEdgeFamily

#print axioms DrawingEdgeFamily.fromDrawing_range
end

end

-- DrawingCrossingCodes
section

noncomputable section

namespace DrawingCrossingCodes

open DrawingEdgeFamily ArcCrossingCount Function Set

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Code (X V : Type*) := X × V × V × V × V

private def ordered (ind : V → ℕ) (e : Edge G) : V × V :=
  if ind e.val.out.1 < ind e.val.out.2 then e.val.out else e.val.out.swap

private theorem ordered_represents (ind : V → ℕ) (e : Edge G) :
    s((ordered ind e).1, (ordered ind e).2) = e.val := by
  unfold ordered
  split_ifs
  · exact e.val.out_eq
  · exact Sym2.eq_swap.trans e.val.out_eq

private theorem ordered_adj (ind : V → ℕ) (e : Edge G) :
    G.Adj (ordered ind e).1 (ordered ind e).2 := by
  change s((ordered ind e).1, (ordered ind e).2) ∈ G.edgeSet
  rw [ordered_represents]
  exact SimpleGraph.mem_edgeFinset.mp e.property

private theorem ordered_lt (ind : V → ℕ) (hi : Injective ind) (e : Edge G) :
    ind (ordered ind e).1 < ind (ordered ind e).2 := by
  unfold ordered
  split_ifs with h
  · exact h
  · apply lt_of_le_of_ne (le_of_not_gt h)
    intro he
    have hh := ordered_adj ind e
    unfold ordered at hh
    rw [if_neg h] at hh
    exact hh.ne (hi he)

private theorem ordered_ofAdj (ind : V → ℕ) (hi : Injective ind) {u v : V}
    (h : G.Adj u v) (hlt : ind u < ind v) : ordered ind (ofAdj h) = (u, v) := by
  have he : s((ordered ind (ofAdj h)).1, (ordered ind (ofAdj h)).2) = s(u,v) :=
    ordered_represents ind (ofAdj h)
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · have hb := ordered_lt ind hi (ofAdj h)
    rw [h₁, h₂] at hb
    exact False.elim ((hlt.trans hb).false)

private def key (ind : V → ℕ) (e : Edge G) : ℕ ×ₗ ℕ :=
  toLex (ind (ordered ind e).1, ind (ordered ind e).2)

private theorem key_injective (ind : V → ℕ) (hi : Injective ind) : Injective (key (G := G) ind) := by
  intro e f h
  have h₁ : (ordered ind e).1 = (ordered ind f).1 := hi (congrArg (fun x => (ofLex x).1) h)
  have h₂ : (ordered ind e).2 = (ordered ind f).2 := hi (congrArg (fun x => (ofLex x).2) h)
  apply Subtype.ext
  rw [← ordered_represents ind e, ← ordered_represents ind f, h₁, h₂]

private def sorted (ind : V → ℕ) (pair : Sym2 (Edge G)) : Edge G × Edge G :=
  if key ind pair.out.1 < key ind pair.out.2 then pair.out else pair.out.swap

private theorem sorted_represents (ind : V → ℕ) (pair : Sym2 (Edge G)) :
    s((sorted ind pair).1, (sorted ind pair).2) = pair := by
  unfold sorted
  split_ifs
  · exact pair.out_eq
  · exact Sym2.eq_swap.trans pair.out_eq

private theorem sorted_lt (ind : V → ℕ) (hi : Injective ind) (pair : Sym2 (Edge G)) (hne : ¬ pair.IsDiag) :
    key ind (sorted ind pair).1 < key ind (sorted ind pair).2 := by
  unfold sorted
  split_ifs with h
  · exact h
  · apply lt_of_le_of_ne (le_of_not_gt h)
    intro he
    exact hne (pair.out_eq ▸ Sym2.mk_isDiag_iff.mpr ((key_injective ind hi he).symm))

private theorem sorted_mk (ind : V → ℕ) (hi : Injective ind) {e f : Edge G}
    (h : key ind e < key ind f) : sorted ind s(e,f) = (e, f) := by
  have he : s((sorted ind s(e,f)).1, (sorted ind s(e,f)).2) = s(e,f) :=
    sorted_represents ind _
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · have hn : ¬ s(e,f).IsDiag := fun hd => h.ne (congrArg (key ind) (Sym2.mk_isDiag_iff.mp hd))
    have hb := sorted_lt ind hi s(e,f) hn
    rw [h₁, h₂] at hb
    exact False.elim ((h.trans hb).false)

def encode {X : Type*} (ind : V → ℕ) (z : X × Sym2 (Edge G)) : Code X V :=
  let pair := sorted ind z.2
  let e := ordered ind pair.1
  let f := ordered ind pair.2
  (z.1, e.1, e.2, f.1, f.2)

theorem encode_injective {X : Type*} (ind : V → ℕ) :
    Injective (encode (X := X) (G := G) ind) := by
  intro x y he
  refine Prod.ext (congrArg (fun z : Code X V => z.1) he) ?_
  have h₁ : (sorted ind x.2).1 = (sorted ind y.2).1 := by
    apply Subtype.ext
    rw [← ordered_represents ind (sorted ind x.2).1, ← ordered_represents ind (sorted ind y.2).1]
    have hu := congrArg (fun z : Code X V => z.2.1) he
    have hv := congrArg (fun z : Code X V => z.2.2.1) he
    change (ordered ind (sorted ind x.2).1).1 = (ordered ind (sorted ind y.2).1).1 at hu
    change (ordered ind (sorted ind x.2).1).2 = (ordered ind (sorted ind y.2).1).2 at hv
    rw [hu, hv]
  have h₂ : (sorted ind x.2).2 = (sorted ind y.2).2 := by
    apply Subtype.ext
    rw [← ordered_represents ind (sorted ind x.2).2, ← ordered_represents ind (sorted ind y.2).2]
    have hu := congrArg (fun z : Code X V => z.2.2.2.1) he
    have hv := congrArg (fun z : Code X V => z.2.2.2.2) he
    change (ordered ind (sorted ind x.2).2).1 = (ordered ind (sorted ind y.2).2).1 at hu
    change (ordered ind (sorted ind x.2).2).2 = (ordered ind (sorted ind y.2).2).2 at hv
    rw [hu, hv]
  rw [← sorted_represents ind x.2, ← sorted_represents ind y.2, h₁, h₂]

/-- The benchmark's ordered tuple encoding is a one-to-one enumeration
of nonvertex crossings by point and unordered edge pair. -/
theorem mem_encoded_iff {X : Type*} (ind : V → ℕ) (hi : Injective ind)
    (vertices : Set X) (arcs : Edge G → Set X) (p : X) (u v w z : V) :
    (p,u,v,w,z) ∈ encode ind '' crossings vertices arcs ↔
      ∃ (h₁ : G.Adj u v) (h₂ : G.Adj w z),
        ind u < ind v ∧ ind w < ind z ∧
        (ind u < ind w ∨ (ind u = ind w ∧ ind v < ind z)) ∧
        ({u,v} : Set V) ≠ {w,z} ∧ p ∈ arcs (ofAdj h₁) ∧ p ∈ arcs (ofAdj h₂) ∧ p ∉ vertices := by
  constructor
  · rintro ⟨⟨x, pair⟩, hcross, heq⟩
    change (x, (ordered ind (sorted ind pair).1).1, (ordered ind (sorted ind pair).1).2,
      (ordered ind (sorted ind pair).2).1, (ordered ind (sorted ind pair).2).2) = _ at heq
    have hp : x = p := congrArg (fun a : Code X V => a.1) heq
    subst x
    cases heq
    have hm : (p, s((sorted ind pair).1,(sorted ind pair).2)) ∈ crossings vertices arcs :=
      (sorted_represents ind pair).symm ▸ hcross
    obtain ⟨hx, hne, h₁, h₂⟩ := mem_crossings.mp hm
    have e₁ := ordered_adj ind (sorted ind pair).1
    have e₂ := ordered_adj ind (sorted ind pair).2
    have he₁ : ofAdj e₁ = (sorted ind pair).1 := Subtype.ext (ordered_represents ind _)
    have he₂ : ofAdj e₂ = (sorted ind pair).2 := Subtype.ext (ordered_represents ind _)
    have hsort := sorted_lt ind hi pair hcross.2.1
    refine ⟨e₁, e₂, ordered_lt ind hi _, ordered_lt ind hi _, ?_, ?_, he₁.symm ▸ h₁, he₂.symm ▸ h₂, hx⟩
    · exact Prod.Lex.toLex_lt_toLex.mp hsort
    · intro he
      apply hne
      rw [← he₁, ← he₂]
      apply Subtype.ext
      exact SetLike.coe_injective (by simpa only [ofAdj, Sym2.coe_mk] using he)
  · rintro ⟨h₁, h₂, hu, hw, hlex, hne, hx₁, hx₂, hx⟩
    have he : ofAdj h₁ ≠ ofAdj h₂ := fun h =>
      hne (by simpa only [ofAdj, Sym2.coe_mk] using congrArg (fun e : Edge G => (e.val : Set V)) h)
    have hk : key ind (ofAdj h₁) < key ind (ofAdj h₂) := by
      unfold key
      rw [ordered_ofAdj ind hi h₁ hu, ordered_ofAdj ind hi h₂ hw]
      exact Prod.Lex.toLex_lt_toLex.mpr hlex
    refine ⟨(p, s(ofAdj h₁,ofAdj h₂)), mem_crossings.mpr ⟨hx, he, hx₁, hx₂⟩, ?_⟩
    dsimp [encode]
    rw [sorted_mk ind hi hk, ordered_ofAdj ind hi h₁ hu, ordered_ofAdj ind hi h₂ hw]

end DrawingCrossingCodes

#print axioms DrawingCrossingCodes.mem_encoded_iff
end

end

-- DrawingRebuild
section

noncomputable section

namespace DrawingRebuild

open DrawingEdgeFamily DrawingCrossingCodes ArcCrossingCount Function Set
open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter

variable {V : Type*} [Fintype V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rebuild the benchmark drawing from paths indexed by undirected edges,
using the template's vertex positions and index order. -/
def toDrawing [DecidableEq V] (D : GraphDrawing G) (F : Family (G := G) D.vertexMap)
    (hinj : ∀ i, Injective (F.arc i))
    (hvert : ∀ i x, x ∈ range D.vertexMap → x ∈ range (F.arc i) →
      x = D.vertexMap (F.src i) ∨ x = D.vertexMap (F.dst i))
    (hfin : ∀ i j, i ≠ j → (range (F.arc i) ∩ range (F.arc j)).Finite) :
    GraphDrawing G where
  ind := D.ind
  ind_injective := D.ind_injective
  vertexMap := D.vertexMap
  vertexMap_injective := D.vertexMap_injective
  edgeArc := fun ⦃_ _⦄ h => F.arcFor h
  no_self_cross := fun _ _ h => F.injective_arcFor hinj h
  no_vertex_on_edge := by
    intro u v w h hwu hwv hw
    change D.vertexMap w ∈ range (F.arcFor h) at hw
    rw [F.range_arcFor] at hw
    rcases F.orient h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases hvert (ofAdj h) (D.vertexMap w) (mem_range_self w) hw with he | he
    · exact hwu (D.vertexMap_injective he |>.trans hu)
    · exact hwv (D.vertexMap_injective he |>.trans hv)
    · exact hwv (D.vertexMap_injective he |>.trans hu)
    · exact hwu (D.vertexMap_injective he |>.trans hv)
  no_double_edge := by
    intro u v h
    change range (F.arcFor h) = range (F.arcFor h.symm)
    rw [F.range_arcFor, F.range_arcFor, ofAdj_symm]
  finite_crossings := by
    intro u v w z h₁ h₂ hne
    change (range (F.arcFor h₁) ∩ range (F.arcFor h₂)).Finite
    rw [F.range_arcFor, F.range_arcFor]
    apply hfin
    intro h
    apply hne
    simpa only [ofAdj, Sym2.coe_mk] using congrArg (fun e : Edge G => (e.val : Set V)) h
  crossings := ((ArcCrossingCount.finite_crossings (range D.vertexMap) _ hfin).image
    (encode D.ind)).toFinset
  crossings_spec := by
    intro p u v w z
    rw [Set.Finite.mem_toFinset, mem_encoded_iff D.ind D.ind_injective]
    have hpath {a b : V} (h : G.Adj a b) :
        range (F.arc (ofAdj h)) = range (F.arcFor h).toFun := (F.range_arcFor h).symm
    simp only [hpath]

theorem numCrossings_eq_ncard (D : GraphDrawing G) (F : Family (G := G) D.vertexMap)
    (hArc : ∀ {u v : V} (h : G.Adj u v), range (D.edgeArc h) = range (F.arc (ofAdj h))) :
    D.numCrossings = (crossings (range D.vertexMap) (fun e => range (F.arc e))).ncard := by
  let C := crossings (range D.vertexMap) (fun e => range (F.arc e))
  have he : (D.crossings : Set (Code Point V)) = encode D.ind '' C := by
    ext x
    obtain ⟨p, u, v, w, z⟩ := x
    rw [Finset.mem_coe, D.crossings_spec, mem_encoded_iff D.ind D.ind_injective]
    have hpath {a b : V} (h : G.Adj a b) :
        range (D.edgeArc h).toFun = range (F.arc (ofAdj h)) := hArc h
    simp only [hpath]
  calc
    D.numCrossings = (D.crossings : Set (Code Point V)).ncard :=
      (Set.ncard_coe_finset _).symm
    _ = (encode D.ind '' C).ncard := congrArg Set.ncard he
    _ = C.ncard := Set.ncard_image_of_injective C (encode_injective D.ind)

/-- Injective changes of plane coordinates preserve the crossing set
up to a bijection on its point coordinate. -/
theorem crossing_ncard_image {X Y E : Type*} (f : X → Y) (hf : Injective f)
    (vertices : Set X) (arcs : E → Set X) :
    (crossings (f '' vertices) (fun i => f '' arcs i)).ncard = (crossings vertices arcs).ncard := by
  let key : X × Sym2 E → Y × Sym2 E := fun z => (f z.1, z.2)
  have hk : Injective key := fun u v h =>
    Prod.ext (hf (congrArg (fun z : Y × Sym2 E => z.1) h))
      (congrArg (fun z : Y × Sym2 E => z.2) h)
  have he : crossings (f '' vertices) (fun i => f '' arcs i) = key '' crossings vertices arcs := by
    ext z
    obtain ⟨p, pair⟩ := z
    induction pair using Sym2.ind with
    | h e j =>
      constructor
      · intro hp
        obtain ⟨hv, hne, ⟨x, hxe, rfl⟩, ⟨y, hyj, heq⟩⟩ := mem_crossings.mp hp
        have hxy := hf heq
        subst y
        exact ⟨(x, s(e,j)), mem_crossings.mpr
          ⟨fun hx => hv ⟨x,hx,rfl⟩, hne, hxe, hyj⟩, rfl⟩
      · rintro ⟨⟨x, pair⟩, h, hh⟩
        have hp : f x = p := congrArg (fun z : Y × Sym2 E => z.1) hh
        have hpair : pair = s(e,j) := congrArg (fun z : Y × Sym2 E => z.2) hh
        subst p
        subst pair
        obtain ⟨hv, hne, he, hj⟩ := mem_crossings.mp h
        refine mem_crossings.mpr ⟨?_, hne, ⟨x, he, rfl⟩, ⟨x, hj, rfl⟩⟩
        rintro ⟨y, hy, heq⟩
        exact hv (hf heq ▸ hy)
  rw [he, Set.ncard_image_of_injective _ hk]

end DrawingRebuild

#print axioms DrawingRebuild.toDrawing
#print axioms DrawingRebuild.numCrossings_eq_ncard
end

end

-- DrawingNormalize
section

noncomputable section

namespace DrawingNormalize

open DrawingEdgeFamily DrawingRebuild Function Set
open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev IsDisjoint (x : Point × V × V × V × V) : Prop :=
  Disjoint (s(x.2.1, x.2.2.1) : Sym2 V).toFinset (s(x.2.2.2.1, x.2.2.2.2) : Sym2 V).toFinset

/-- Eliminate an intersection between edges with a common vertex. -/
theorem remove_adjacent (D : GraphDrawing G) {x : Point × V × V × V × V}
    (hx : x ∈ D.crossings) (hadjacent : ¬IsDisjoint x) :
    ∃ D' : GraphDrawing G, D'.numCrossings < D.numCrossings := by
  classical
  obtain ⟨p, u, v, w, z⟩ := x
  obtain ⟨h₁, h₂, _, _, _, hne, hp₁, hp₂, hpvert⟩ := (D.crossings_spec p u v w z).mp hx
  change ¬ Disjoint (s(u,v) : Sym2 V).toFinset (s(w,z) : Sym2 V).toFinset at hadjacent
  have hroot : ∃ root, root ∈ (s(u,v) : Sym2 V).toFinset ∧
      root ∈ (s(w,z) : Sym2 V).toFinset := by
    by_contra hn
    exact hadjacent (Finset.disjoint_left.mpr fun root h₁ h₂ => hn ⟨root, h₁, h₂⟩)
  obtain ⟨root, hroot₁, hroot₂⟩ := hroot
  let F := fromDrawing D root
  let e := ofAdj h₁
  let j := ofAdj h₂
  have hejne : e ≠ j := by
    intro he
    apply hne
    simpa only [e, j, ofAdj, Sym2.coe_mk] using congrArg (fun e : Edge G => (e.val : Set V)) he
  let c := Complex.equivRealProdCLM.symm
  let Fc := F.map c c.continuous
  have hFi (i : Edge G) : Injective (F.arc i) := by
    change Injective ((fromDrawing D root).arc i)
    rw [fromDrawing_arc]
    exact D.no_self_cross _ _ _
  have horig (i j : Edge G) (hij : i ≠ j) : (range (F.arc i) ∩ range (F.arc j)).Finite := by
    change (range ((fromDrawing D root).arc i) ∩ range ((fromDrawing D root).arc j)).Finite
    rw [fromDrawing_arc, fromDrawing_arc]
    apply D.finite_crossings
    intro he
    apply hij
    apply Subtype.ext
    apply SetLike.coe_injective
    simpa only [← F.represents i, ← F.represents j, Sym2.coe_mk] using he
  have hc_range (i : Edge G) : range (Fc.arc i) = c '' range (F.arc i) :=
    F.range_map c c.continuous i
  have hc_old (i : Edge G) : Injective (Fc.arc i) := c.injective.comp (hFi i)
  have hc_ends (i : Edge G) : c (D.vertexMap (Fc.src i)) ≠ c (D.vertexMap (Fc.dst i)) :=
    fun h => (F.adj i).ne (D.vertexMap_injective (c.injective h))
  have hc_vert (i : Edge G) (x : ℂ) (hx : x ∈ range (c ∘ D.vertexMap))
      (hpath : x ∈ range (Fc.arc i)) :
      x = c (D.vertexMap (Fc.src i)) ∨ x = c (D.vertexMap (Fc.dst i)) := by
    obtain ⟨a, rfl⟩ := hx
    rw [hc_range] at hpath
    obtain ⟨b, hb, hba⟩ := hpath
    have hab := c.injective hba
    change b = D.vertexMap a at hab
    subst b
    change D.vertexMap a ∈ range ((fromDrawing D root).arc i) at hb
    rw [fromDrawing_arc] at hb
    by_cases hsrc : a = F.src i
    · exact Or.inl (congrArg (c ∘ D.vertexMap) hsrc)
    · by_cases hdst : a = F.dst i
      · exact Or.inr (congrArg (c ∘ D.vertexMap) hdst)
      · exact False.elim (D.no_vertex_on_edge _ _ a (F.adj i) hsrc hdst hb)
  have hc_fin (i j : Edge G) (hij : i ≠ j) : (range (Fc.arc i) ∩ range (Fc.arc j)).Finite := by
    rw [hc_range, hc_range, ← Set.image_inter c.injective]
    exact (horig i j hij).image c
  have hc_point : c p ∉ range (c ∘ D.vertexMap) := by
    rintro ⟨a, ha⟩
    exact hpvert ⟨a, c.injective ha⟩
  have he_range : c p ∈ range (Fc.arc e) := by
    rw [hc_range]
    exact ⟨p, (fromDrawing_range D root h₁).symm ▸ hp₁, rfl⟩
  have hj_range : c p ∈ range (Fc.arc j) := by
    rw [hc_range]
    exact ⟨p, (fromDrawing_range D root h₂).symm ▸ hp₂, rfl⟩
  have hsrc_eq : c (D.vertexMap (Fc.src e)) = c (D.vertexMap (Fc.src j)) := by
    change c (D.vertexMap ((fromDrawing D root).src e)) =
      c (D.vertexMap ((fromDrawing D root).src j))
    rw [fromDrawing_src D e (Sym2.mem_toFinset.mp hroot₁),
      fromDrawing_src D j (Sym2.mem_toFinset.mp hroot₂)]
  obtain ⟨new, hnewi, hnewv, hnewf, hless⟩ := ArcCrossingReduction.remove_one
    (range (c ∘ D.vertexMap)) (finite_range _) (fun i => c (D.vertexMap (Fc.src i)))
    (fun i => c (D.vertexMap (Fc.dst i))) Fc.arc hc_old hc_ends
    (fun i => ⟨mem_range_self (Fc.src i), mem_range_self (Fc.dst i)⟩)
    hc_vert hc_fin (c p) hc_point hejne hsrc_eq he_range hj_range
  let F' : Family (G := G) D.vertexMap :=
    { src := Fc.src
      dst := Fc.dst
      represents := Fc.represents
      arc := fun i => ((new i).map c.symm.continuous).cast
        (c.symm_apply_apply _).symm (c.symm_apply_apply _).symm }
  have hF'range (i : Edge G) : range (F'.arc i) = c.symm '' range (new i) := by
    change range (c.symm ∘ new i) = _
    exact Set.range_comp c.symm (new i)
  have hF'i (i : Edge G) : Injective (F'.arc i) := c.symm.injective.comp (hnewi i)
  have hF'v (i : Edge G) (x : Point) (hx : x ∈ range D.vertexMap)
      (hpath : x ∈ range (F'.arc i)) : x = D.vertexMap (F'.src i) ∨ x = D.vertexMap (F'.dst i) := by
    obtain ⟨a, rfl⟩ := hx
    rw [hF'range] at hpath
    obtain ⟨b, hb, he⟩ := hpath
    have hbc : b = c (D.vertexMap a) := c.symm.injective (he.trans (c.symm_apply_apply _).symm)
    subst b
    rcases hnewv i _ (mem_range_self a) hb with h | h
    · exact Or.inl (c.injective h)
    · exact Or.inr (c.injective h)
  have hF'f (i j : Edge G) (hij : i ≠ j) : (range (F'.arc i) ∩ range (F'.arc j)).Finite := by
    rw [hF'range, hF'range, ← Set.image_inter c.symm.injective]
    exact (hnewf i j hij).image c.symm
  let D' := toDrawing D F' hF'i hF'v hF'f
  refine ⟨D', ?_⟩
  have hD' : ∀ {a b : V} (h : G.Adj a b),
      range (D'.edgeArc h) = range (F'.arc (ofAdj h)) := by
    intro a b h
    change range (F'.arcFor h) = _
    exact F'.range_arcFor h
  have hD : ∀ {a b : V} (h : G.Adj a b),
      range (D.edgeArc h) = range (F.arc (ofAdj h)) :=
    fun h => (fromDrawing_range D root h).symm
  rw [numCrossings_eq_ncard D' F' hD', numCrossings_eq_ncard D F hD]
  change (ArcCrossingCount.crossings (range D.vertexMap) (fun i => range (F'.arc i))).ncard < _
  have hvertices : range D.vertexMap = c.symm '' range (c ∘ D.vertexMap) := by
    rw [← Set.range_comp]
    exact congrArg range (funext fun a => (c.symm_apply_apply (D.vertexMap a)).symm)
  have hnc : (ArcCrossingCount.crossings (range D.vertexMap) (fun i => range (F'.arc i))).ncard =
      (ArcCrossingCount.crossings (range (c ∘ D.vertexMap)) (fun i => range (new i))).ncard := by
    rw [hvertices, show (fun i => range (F'.arc i)) = _ from funext hF'range]
    exact crossing_ncard_image c.symm c.symm.injective _ _
  have hoc : (ArcCrossingCount.crossings (range (c ∘ D.vertexMap)) (fun i => range (Fc.arc i))).ncard =
      (ArcCrossingCount.crossings (range D.vertexMap) (fun i => range (F.arc i))).ncard := by
    rw [Set.range_comp, show (fun i => range (Fc.arc i)) = _ from funext hc_range]
    exact crossing_ncard_image c c.injective _ _
  rwa [hnc, ← hoc]

/-- Every drawing admits a normalization with no larger crossing count. -/
theorem normalize (D : GraphDrawing G) :
    ∃ D' : GraphDrawing G, D'.numCrossings ≤ D.numCrossings ∧
      ∀ x ∈ D'.crossings, IsDisjoint x := by
  suffices ∀ n (A : GraphDrawing G), A.numCrossings = n →
      ∃ B : GraphDrawing G, B.numCrossings ≤ A.numCrossings ∧
        ∀ x ∈ B.crossings, IsDisjoint x from this _ D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn
    by_cases hall : ∀ x ∈ A.crossings, IsDisjoint x
    · exact ⟨A, le_rfl, hall⟩
    · have hbad : ∃ x ∈ A.crossings, ¬ IsDisjoint x := by
        by_contra hn
        apply hall
        intro x hx
        by_contra h
        exact hn ⟨x, hx, h⟩
      obtain ⟨x, hx, hbad⟩ := hbad
      obtain ⟨A', hlt⟩ := remove_adjacent A hx hbad
      obtain ⟨B, hB, hsafe⟩ := ih A'.numCrossings (hlt.trans_eq hn) A' rfl
      exact ⟨B, hB.trans hlt.le, hsafe⟩

end DrawingNormalize

#print axioms DrawingNormalize.normalize
end

end

namespace DrawingCrossingProof

open Autoform_Graph_Theory_and_Additive_Combinatorics_graph_theory_theorem_8_2_5_szemeredi_trotter

theorem crossingNumber_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (dense : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    ENNReal.ofReal ((1 / 64 : ℝ) * (G.edgeFinset.card : ℝ) ^ 3 /
      (Fintype.card V : ℝ) ^ 2) ≤ (CrossingNumber G : ENNReal) :=
  CrossingDeletion.crossingNumber_bound_of_normalization G DrawingNormalize.normalize
    DrawingPlanarBound.edge_bound dense

end DrawingCrossingProof

#print axioms DrawingCrossingProof.crossingNumber_bound
