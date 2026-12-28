import AdS5CFT4.Protected.DilatinoSourceProfile
import AdS5CFT4.Protected.RS5BoundaryVariation
import AdS5CFT4.Moduli.D3Newton

/-! Both source chirality signs of the selected spin-1/2
first-order canonical boundary action. The physical kinetic coefficient
K is specified independently (not copied from a scalar or fitted to CFT).
The 10d fermion/source convention still has to be matched to a concrete
interacting boundary operator. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.Protected.RS5 AdS5CFT4.SUSY.SchurKK AdS5CFT4.Moduli Matrix Real
def spinPr(p:ℂ)(v:V):V:=Pr p *ᵥv
lemma spin_split(v:V):v=spinPr 1 v+spinPr (-1) v:=by
  exact split_chiral (fun _=>v) 0
lemma spin_gamma_split(v:V):Γ 0 *ᵥv=spinPr 1 v-spinPr (-1) v:=by
  have P:spinPr 1 v=chiral 1 (fun _=>v) 0:=rfl
  have M:spinPr (-1) v=chiral (-1) (fun _=>v) 0:=rfl
  rw [P,M]
  conv_lhs=>arg 2;rw [spin_split v,P,M]
  rw [Matrix.mulVec_add,radial_chiral 1 (Or.inl rfl),radial_chiral (-1) (Or.inr rfl),one_smul,neg_one_smul,sub_eq_add_neg]
/-- The sign-sourced first-order boundary term is −s K〈b,ψ_{−s}〉.
The raw outward flux is −K〈b,Γ0 δψ〉. Only source variations remain
in the chosen positive-mass/negative-mass standard quantizations. -/
theorem canonical_spin_sources(K s:ℂ)(hs:s=1∨s= -1)(b db:DualV)(v dv:V):
    -K*b (Γ 0 *ᵥdv)-s*K*(db (spinPr (-s) v)+b (spinPr (-s) dv))=
       -s*K*db (spinPr (-s) v)-s*K*b (spinPr s dv):=by
  rw [spin_gamma_split,map_sub]
  rcases hs with rfl|rfl <;>norm_num <;>ring
lemma cutoff_cross(n:ℕ){z:ℝ}(hz:0<z):z^(-4:ℝ)*z^(4-Delta n)*z^(Delta n)=1:=by
  rw [←Real.rpow_add hz,←Real.rpow_add hz,show -4+(4-Delta n)+Delta n=0 by ring,rpow_zero]
/-- Actual nonlocal source-coefficient magnitude with dimensionless
kinetic coefficient K=kappa L³/(16πG5); kappa is an explicit field
normalization input. No extra scalar 2m or a fitted source factor. -/
def coefficient(n:ℕ)(L G5 kappa:ℝ):ℝ:=kappa*L^3/(16*π*G5)*Cn n
theorem quantized_coefficient{gs α L G10 G5 r:ℝ}
   (hg:0<gs)(ha:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)
   (N n:ℕ)(kappa:ℝ)(quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
   (iib:16*π*G10=(2*π)^7*gs^2*α^4)(eh:EHZeroModeMatches L G10 G5):
   coefficient n L G5 kappa=kappa*(N:ℝ)^2*((n:ℝ)-1)*((n:ℝ)-2)/(8*π^4):=by
  have H:=D3_five_newton_factor hg ha hL h10 h5 hr N quantized iib eh
  have K:L^3/(16*π*G5)=(N:ℝ)^2/(8*π^2):=by
    calc _=(π*L^3/(8*G5))/(2*π^2):=by field_simp [Real.pi_ne_zero,h5.ne'];ring
         _=_:=by rw [H];ring
  unfold coefficient Cn
  rw [show kappa*L^3/(16*π*G5)=kappa*(L^3/(16*π*G5)) by ring,K]
  field_simp [Real.pi_ne_zero] <;>ring
#print axioms canonical_spin_sources
#print axioms cutoff_cross
#print axioms quantized_coefficient
end AdS5CFT4.Protected.Dilatino
