import AdS5CFT4.SUSY.LatitudeEuclideanReduction
/-! The two classical Euclidean cap saddles realize the identical
8-complex-dimensional angular-invariant positive Weyl doublet
seed family. The same actual four-gamma submodule was independently
computed on the SYM side. This is not a claim of full quantum
Wilson-loop equality or unrestricted supersymmetry completeness
outside the selected angular-invariant classical sector. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

lemma PB_square:(P*B)*(P*B)= -1:=by
 rw [show (P*B)*(P*B)=P*(B*P)*B by noncomm_ring,lg_anti 3 0 (by decide),mul_neg,neg_mul,
     show P*(P*B)*B=(P*P)*(B*B) by noncomm_ring,lg_sq 0,lg_sq 3,mul_one]
lemma PQ_PB:(P*Q)*(P*B)= -(Q*B):=by
 rw [show (P*Q)*(P*B)=P*(Q*P)*B by noncomm_ring,lg_anti 1 0 (by decide),mul_neg,neg_mul,
    ←mul_assoc,lg_sq 0,one_mul]
lemma PB_PQ:(P*B)*(P*Q)=Q*B:=by
 rw [show (P*B)*(P*Q)=P*(B*P)*Q by noncomm_ring,lg_anti 3 0 (by decide),mul_neg,neg_mul,
    ←mul_assoc,lg_sq 0,one_mul,lg_anti 3 1 (by decide),neg_neg]
theorem boundaryJ_sq(c s:ℝ)(h:c^2+s^2=1):boundaryJ c s*boundaryJ c s= -(1:M32):=by
 unfold boundaryJ
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,PQ_square,PB_square,PQ_PB,PB_PQ,smul_neg]
 have E:((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ))=1:=by
  exact_mod_cast (show c*c+s*s=1 by simpa [pow_two] using h)
 calc
  _= -(((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ)) • (1:M32)):=by module
  _=_:=by rw [E,one_smul]
lemma boundaryJ_even(c s:ℝ):chirality*boundaryJ c s=boundaryJ c s*chirality:=by
 rw [boundaryJ,mul_add,mul_smul_comm,mul_smul_comm,even_pair,even_pair,add_mul,smul_mul_assoc,smul_mul_assoc]
lemma HP_anti:H*P= -(P*H):=by
 unfold H
 calc
  _=P*Q*A*(B*P):=by noncomm_ring
  _= -(P*Q*(A*P)*B):=by rw [lg_anti 3 0 (by decide)];noncomm_ring
  _=P*(Q*P)*A*B:=by rw [lg_anti 2 0 (by decide)];noncomm_ring
  _=_:=by rw [lg_anti 1 0 (by decide)];noncomm_ring
lemma HQ_anti:H*Q= -(Q*H):=by
 rw [Q_H,neg_neg]
 unfold H
 calc
  _=P*Q*A*(B*Q):=by noncomm_ring
  _= -(P*Q*(A*Q)*B):=by rw [lg_anti 3 1 (by decide)];noncomm_ring
  _=P*(Q*Q)*A*B:=by rw [lg_anti 2 1 (by decide)];noncomm_ring
  _=_:=by rw [lg_sq 1,mul_one]
lemma boundaryJ_H(c s:ℝ):H*boundaryJ c s=boundaryJ c s*H:=by
 rw [boundaryJ,mul_add,mul_smul_comm,mul_smul_comm,mixed_comm_anti _ _ _ HP_anti HQ_anti,
   mixed_comm_anti _ _ _ HP_anti HB_anti,add_mul,smul_mul_assoc,smul_mul_assoc]

def boundaryJ16(c s:ℝ):M16:=evenBlock (boundaryJ c s)
def seedPartner(c s:ℝ)(u:V16):V16:=Complex.I • (boundaryJ16 c s *ᵥ u)
lemma partner_action(c s:ℝ)(u:V16):
 Complex.I • (boundaryJ c s *ᵥ left u)=left (seedPartner c s u):=by
 rw [even_action _ (boundaryJ_even c s),seedPartner,boundaryJ16,left_smul]
lemma partner_twice(c s:ℝ)(h:c^2+s^2=1)(u:V16):
 seedPartner c s (seedPartner c s u)=u:=by
 apply left_inj_real
 rw [←partner_action,←partner_action,Matrix.mulVec_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
  Matrix.mulVec_mulVec,boundaryJ_sq c s h,Matrix.neg_mulVec,Matrix.one_mulVec,neg_neg]
lemma partner_preserved(c s:ℝ)(u:V16)(h:u∈LatHalf):seedPartner c s u∈LatHalf:=by
 rw [LatHalf_cond] at *
 apply left_inj_real
 unfold H16
 rw [←even_action _ H_even,←partner_action,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
  boundaryJ_H,←Matrix.mulVec_mulVec,even_action _ H_even,←H16,h,partner_action]
theorem boundary_all_seeds(c s:ℝ)(h:c^2+s^2=1)(u v:V16):
 (u∈LatHalf ∧ v∈LatHalf ∧ boundaryκ c s (left u,left v)=(left u,left v)) ↔
 ∃w:LatHalf,u=w.val ∧ v=seedPartner c s w.val:=by
 constructor
 · rintro ⟨hu,hv,H⟩
   have E:=congrArg Prod.snd H
   change Complex.I • (boundaryJ c s *ᵥ left u)=left v at E
   rw [partner_action] at E
   exact ⟨⟨u,hu⟩,rfl,(left_inj_real E).symm⟩
 · rintro ⟨w,rfl,rfl⟩
   refine ⟨w.property,partner_preserved c s w.val w.property,?_⟩
   apply Prod.ext
   · change Complex.I • (boundaryJ c s *ᵥ left (seedPartner c s w.val))=left w.val
     rw [partner_action,partner_twice c s h]
   · exact partner_action c s w.val
theorem both_regular_caps(c s e ρ θ:ℝ)(h0:c^2+s^2=1)(hc:|c|≤1)(he:e^2=1)(hρ:0<ρ)
 (hcos:Real.cos θ=capCos c e (Real.cosh ρ))
 (hsin:Real.sin θ=capSin c s e (Real.sinh ρ) (Real.cosh ρ))
 (u v:V16)(hu:u∈LatHalf)(hv:v∈LatHalf):
 eK (Real.sinh ρ) (Real.sin θ) (capSlope c s e (Real.cosh ρ)) (ew ρ θ (left u,left v))=
 ew ρ θ (left u,left v) ↔ v=seedPartner c s u:=by
 have E(a:V16)(ha:a∈LatHalf):H *ᵥ left a=left a:=by
  rw [LatHalf_cond] at ha
  rw [even_action _ H_even,←H16,ha]
 have F:=actual_cap_projection c s e ρ θ h0 hc he hρ hcos hsin (left u,left v) (E u hu) (E v hv)
 dsimp only at F
 rw [F]
 constructor
 · intro H
   have L:=congrArg Prod.snd H
   change Complex.I • (boundaryJ c s *ᵥ left u)=left v at L
   rw [partner_action] at L
   exact (left_inj_real L).symm
 · intro H
   exact ((boundary_all_seeds c s h0 u v).mpr ⟨⟨u,hu⟩,rfl,H⟩).2.2

theorem euclidean_selected_dim:Module.finrank ℂ LatHalf=8:=latitude_complex_dim
#print axioms boundaryJ_sq
#print axioms boundary_all_seeds
#print axioms both_regular_caps
#print axioms euclidean_selected_dim
end AdS5CFT4.SUSY.IIBSpin.Latitude
