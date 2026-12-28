import AdS5CFT4.Gauge.GravitinoPoleConnection
/-! The true projected v equation at the regular horizon.
The affine vector connection shifts the spinor obstruction by
−f′/2. The radial component and arbitrary radial v jet drop
out of this projection, not of the full coupled RS equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitinoPole
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix gamma)
open DilatinoPole
open AdS5CFT4.Moduli.Black (lapse lapseD)
def readM(w:V):ℂ:=(w (Sum.inl 0)-w (Sum.inr 0))/2
theorem readM_add(w z:V):readM (w+z)=readM w+readM z:=by unfold readM;simp [Pi.add_apply];ring
theorem readM_sub(w z:V):readM (w-z)=readM w-readM z:=by unfold readM;simp [Pi.sub_apply];ring
theorem readM_smul(c:ℂ)(w:V):readM (c • w)=c*readM w:=by unfold readM;simp [Pi.smul_apply];ring
theorem readM_neg(w:V):readM (-w)=-readM w:=by unfold readM;simp [Pi.neg_apply];ring
theorem readM_zero:readM (0:V)=0:=by simp [readM]
theorem readM_polar(e p q:ℂ):readM (polar e p q)=q:=by
  simp [readM,polar,seedP,seedM,eig,Pi.add_apply,Pi.smul_apply,Pi.neg_apply] <;>ring
theorem readM_radial_null(w:V):readM (Γr 0*ᵥw)=0:=by
  unfold Γr a b readM
  norm_num [Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,RNDirac.gamma,RNDirac.gammaScale,
    Γ,radial,AdS5CFT4.SUSY.SchurKK.fourth,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    Fin.sum_univ_two,Matrix.fromBlocks,Matrix.one_apply,Matrix.zero_apply,Matrix.vecHead,Matrix.vecTail]
theorem readM_time(e p q:ℂ):readM (Γv*ᵥpolar e p q)=2*p:=by
  unfold Γv polar
  simp only [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,radial_P,radial_M,time_P,time_M,
    smul_neg,readM_add,readM_smul,readM_neg]
  have P:readM (seedP e)=0:=by simpa [polar] using readM_polar e 1 0
  have M:readM (seedM e)=1:=by simpa [polar] using readM_polar e 0 1
  rw [P,M];ring
theorem readM_space {e:ℂ}(he:e^2=1)(p q:ℂ):readM (gamma 1*ᵥpolar e p q)= -e*q:=by
  unfold polar
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,space_P he,space_M he,readM_add,readM_smul]
  have P:readM (seedP e)=0:=by simpa [polar] using readM_polar e 1 0
  have M:readM (seedM e)=1:=by simpa [polar] using readM_polar e 0 1
  rw [P,M];ring
theorem actual_horizon_v_projection {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)(ω k:ℂ)
    (ψ:VectorSpin)(dv:V){e p q:ℂ}(he:e^2=1)(hv:ψ 4=polar e p q):
    readM (reducedV L H H m ω k ψ dv)=
      (-(2*(H:ℂ)/(L:ℂ)^2)-2*I*ω)*p+(-I*e*k*(L:ℂ)/(H:ℂ)-(m:ℂ))*q:=by
  obtain ⟨F,D⟩:=true_horizon_lapse hl hh
  unfold reducedV reduced
  simp only [F,D,hv,ofReal_zero,zero_smul,sub_zero,
    readM_add,readM_sub,readM_smul,readM_radial_null,readM_time,readM_space he,readM_polar]
  push_cast
  ring
def upperFreq(L H:ℝ):ℂ:=I*(H:ℂ)/(L:ℂ)^2
/-- Only this actual projected equation loses its constraint.
Independent component equations, gauge conditions and UV transfer
are intentionally not included in the conclusion. -/
theorem upper_obstruction_iff {L H:ℝ}(hl:0<L)(hh:0<H)(m:ℝ)(ω k:ℂ)
    {e:ℂ}(he:e^2=1):
    (∀ψ:VectorSpin,∀dv:V,∀p q:ℂ,ψ 4=polar e p q→
       readM (reducedV L H H m ω k ψ dv)=0)↔
       ω=upperFreq L H ∧ k=specialMomentum L H m e:=by
  have E:(∀p q dp,rowM L (lapse L H H) H (lapseD L H H) m (-ω) k e p q dp=0)↔
      -ω=specialFreq L H ∧ k=specialMomentum L H m e:=both_free_iff hl hh m (-ω) k e he
  have A:∀p q dp,rowM L (lapse L H H) H (lapseD L H H) m (-ω) k e p q dp=
      (-(2*(H:ℂ)/(L:ℂ)^2)-2*I*ω)*(-p)+(-I*e*k*(L:ℂ)/(H:ℂ)-(m:ℂ))*q:=by
    intro p q dp
    rw [actual_horizon_obstruction hl hh]
    ring
  have S:(-ω=specialFreq L H)↔ω=upperFreq L H:=by
    unfold specialFreq upperFreq
    constructor <;>intro J <;>linear_combination -J
  rw [S] at E
  rw [←E]
  constructor
  · intro h p q dp
    rw [A]
    exact (actual_horizon_v_projection hl hh m ω k (fun _=>polar e (-p) q) 0 he rfl).symm.trans
      (h _ 0 (-p) q rfl)
  · intro h ψ dv p q hv
    rw [actual_horizon_v_projection hl hh m ω k ψ dv he hv]
    have B:=h (-p) q 0
    rw [A,neg_neg] at B
    exact B
theorem selected_mass_location {L H:ℝ}(hl:0<L)(hh:0<H){e:ℂ}(he:e^2=1):
    upperFreq L H= I*(Real.pi:ℂ)*(temp L H:ℂ) ∧
    specialMomentum L H (3/(2*L)) e=I*e*(3/2:ℂ)*(Real.pi:ℂ)*(temp L H:ℂ):=by
  have A:=actual_IIB_locations hl hh he
  rw [ThermalDilatino.physical_mass] at A
  constructor
  · unfold upperFreq temp
    push_cast
    field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr Real.pi_ne_zero]
  · exact A.2
#print axioms readM_radial_null
#print axioms actual_horizon_v_projection
#print axioms upper_obstruction_iff
#print axioms selected_mass_location
end AdS5CFT4.Gauge.GravitinoPole
