import AdS5CFT4.Perturbative.ThreeGapDynamics
import AdS5CFT4.Perturbative.BMNTopology

/-! # Three-magnon Bethe solution in the actual finite-color trace algebra

The counting-graph transpose moves the full six-plane-wave eigenfunction onto
the true nearest-neighbor action of every cyclic trace. The full D₂ then adds
the exact finite-N contraction remainder. Root equations and total momentum
one are explicit; degeneracies or zero Bethe vectors are not ruled out in
generality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def amplitude (u v w : ℂ) {J : ℕ} (p : Config J) := gapWave u v w p.r p.s p.t
def traceOf {J : ℕ} (a : Config J) : Pol ι ℂ := three a.r a.s a.t
def actualBethe (J : ℕ) (u v w : ℂ) : Pol ι ℂ :=
  ∑ x : Config J, MvPolynomial.C (amplitude u v w x)*traceOf x
def scatteringRemainder (J : ℕ) (u v w : ℂ) : Pol ι ℂ :=
  ∑ x : Config J, MvPolynomial.C (amplitude u v w x)*nonplanar (word3 x.r x.s x.t)

theorem graph_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {J : ℕ}
    (F : Config (J+1) → A) (p : Config (J+1)) :
    graphH (fun q=>f (F q)) p=f (graphH F p) := by
  simp [graphH,edge,edgeHalf,map_sum,apply_ite f]

theorem coefficient_eq {J : ℕ} (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (hp : u*v*w=1)
    (au : quant (J+4) u v w) (av : quant (J+4) v w u) (aw : quant (J+4) w u v) (x : Config (J+1)) :
    graphH (amplitude u v w) x = en u v w*amplitude u v w x := by
  change graphH (fun q=> gapWave u v w q.r q.s q.t) x = en u v w*gapWave u v w x.r x.s x.t
  rw [graph_readout,gap_scattering_stencil u v w hu hv hw hp]
  rw [show x.r+x.s+x.t+3=J+4 by have := x.total;omega]
  apply periodic_three_scattering _ _ _ _ hu hv hw au av aw <;> have := x.total <;> omega

/-- Every allowed momentum triple yields the full cyclic polynomial eigenidentity,
not only a formal energy and not just the noncontact Schrödinger equation. -/
theorem actual_planar_Bethe (J : ℕ) (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hp : u*v*w=1) (au : quant (J+4) u v w) (av : quant (J+4) v w u) (aw : quant (J+4) w u v) :
    (∑ x : Config (J+1), MvPolynomial.C (amplitude u v w x)*planarH (word3 x.r x.s x.t) : Pol ι ℂ)
      = MvPolynomial.C (en u v w)*actualBethe (J+1) u v w := by
  have H (x : Config (J+1)) : (planarH (word3 x.r x.s x.t) : Pol ι ℂ)=graphH traceOf x := by
    exact (physical_gap x.r x.s x.t).trans (graph_readout (three (ι:=ι) (R:=ℂ)) x).symm
  simp only [H]
  rw [graph_symmetric]
  simp only [graph_map,coefficient_eq _ _ _ hu hv hw hp au av aw,map_mul,actualBethe,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem full_color_Bethe (J : ℕ) (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hp : u*v*w=1) (au : quant (J+4) u v w) (av : quant (J+4) v w u) (aw : quant (J+4) w u v) :
    oneLoop (actualBethe (J+1) u v w : Pol ι ℂ) = (Fintype.card ι:Pol ι ℂ)*
      MvPolynomial.C (en u v w)*actualBethe (J+1) u v w+scatteringRemainder (J+1) u v w := by
  conv_lhs => rw [actualBethe,BMN.loop_sum]
  conv_rhs => rw [mul_assoc,←actual_planar_Bethe J u v w hu hv hw hp au av aw]
  simp only [BMN.loop_scale,traceOf,three,planar_and_nonplanar,mul_add,Finset.sum_add_distrib,
    scatteringRemainder,Finset.mul_sum]
  rw [add_left_inj]
  apply Finset.sum_congr rfl
  intro x _
  ring

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.actual_planar_Bethe
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.full_color_Bethe
