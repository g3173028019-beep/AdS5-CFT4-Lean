import AdS5CFT4.SUSY.STUBPSAngularClifford
import Mathlib.Analysis.Complex.Trigonometric

/-! Actual source reduced time and angular differential system of
hep-th/9807187 Eq.6 on one genuine S³ coordinate patch. No global
spin-frame atlas, and no independent rederivation of the entire
original gravitino reduction. All derivatives are genuine
real HasDerivAt of the explicit trigonometric spinor. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS
open AdS5CFT4.SUSY.SchurKK

lemma rot_action (A:M)(t:ℝ)(v:V4):
 rot A t *ᵥ v=Real.cos (t/2) • v+Real.sin (t/2) • (A *ᵥ v):=by
 simp [rot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
lemma along_action (L A:M)(t:ℝ)(v:V4):
 L *ᵥ (rot A t *ᵥ v)=Real.cos (t/2) • (L *ᵥ v)+Real.sin (t/2) • ((L*A) *ᵥ v):=by
 rw [rot_action,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec]
lemma along_generator (L A:M)(sq:A*A= -1)(t:ℝ)(v:V4):
 (L*A) *ᵥ (rot A t *ᵥ v)=
 Real.cos (t/2) • ((L*A) *ᵥ v)-Real.sin (t/2) • (L *ᵥ v):=by
 rw [along_action,Matrix.mul_assoc,sq,mul_neg,mul_one,Matrix.neg_mulVec,smul_neg,sub_eq_add_neg]
theorem along_jet (L A:M)(sq:A*A= -1)(t:ℝ)(v:V4):
 HasDerivAt (fun t=>L *ᵥ (rot A t *ᵥ v))
 ((1/2:ℝ) • ((L*A) *ᵥ (rot A t *ᵥ v))) t:=by
 have hc:HasDerivAt (fun t:ℝ=>Real.cos (t/2)) (-Real.sin (t/2)/2) t:=by
  convert (((hasDerivAt_id' t).div_const 2).cos) using 1 <;>ring
 have hs:HasDerivAt (fun t:ℝ=>Real.sin (t/2)) (Real.cos (t/2)/2) t:=by
  convert (((hasDerivAt_id' t).div_const 2).sin) using 1 <;>ring
 simp_rw [along_action L A]
 apply ((hc.smul_const (L *ᵥ v)).add (hs.smul_const ((L*A) *ᵥ v))).congr_deriv
 rw [along_generator L A sq]
 module

def angularWave (θ φ ψ:ℝ)(v:V4):V4:=
 rot (-Aang) θ *ᵥ (rot Bang φ *ᵥ (rot (-Cang) ψ *ᵥ v))
theorem theta_KSE (θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun θ=>angularWave θ φ ψ v) ((1/2:ℝ) • ((-Aang) *ᵥ angularWave θ φ ψ v)) θ:=by
 let w:V4:=rot Bang φ *ᵥ (rot (-Cang) ψ *ᵥ v)
 have h:=along_jet (1:M) (-Aang) (rot_neg_sq Aang_sq) θ w
 have ef:(fun t:ℝ=>(1:M) *ᵥ (rot (-Aang) t *ᵥ w))=(fun t:ℝ=>rot (-Aang) t *ᵥ w):=
  funext fun t=>Matrix.one_mulVec _
 rw [ef,Matrix.one_mul] at h
 change HasDerivAt (fun t:ℝ=>rot (-Aang) t *ᵥ w) _ θ
 exact h

theorem phi_KSE (θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun φ=>angularWave θ φ ψ v)
 ((1/2:ℝ) • ((Real.cos θ • Bang-Real.sin θ • Dang) *ᵥ angularWave θ φ ψ v)) φ:=by
 have h:=along_jet (rot (-Aang) θ) Bang Bang_sq φ (rot (-Cang) ψ *ᵥ v)
 rw [angular_phi_transport,←Matrix.mulVec_mulVec] at h
 exact h

lemma psi_transport_mul (θ φ:ℝ):
 (rot (-Aang) θ*rot Bang φ)*(-Cang)=
 (-(Real.cos θ • Cang+Real.sin θ • Eang))*(rot (-Aang) θ*rot Bang φ):=by
 rw [mul_neg,mul_assoc,rot_comm BC,←mul_assoc,angular_psi_transport,mul_assoc,neg_mul]
theorem psi_KSE (θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun ψ=>angularWave θ φ ψ v)
 ((1/2:ℝ) • ((-(Real.cos θ • Cang+Real.sin θ • Eang)) *ᵥ angularWave θ φ ψ v)) ψ:=by
 have h:=along_jet (rot (-Aang) θ*rot Bang φ) (-Cang) (rot_neg_sq Cang_sq) ψ v
 rw [psi_transport_mul] at h
 unfold angularWave
 simpa only [Matrix.mulVec_mulVec,mul_assoc] using h

def angMatrix (θ φ ψ:ℝ):M:=rot (-Aang) θ*rot Bang φ*rot (-Cang) ψ
lemma angular_matrix (θ φ ψ:ℝ)(v:V4):angularWave θ φ ψ v=angMatrix θ φ ψ *ᵥ v:=by
 simp [angularWave,angMatrix,Matrix.mulVec_mulVec,mul_assoc]
lemma matrix_comm {A B C:M}(hA:A*C=C*A)(hB:B*C=C*B):A*B*C=C*(A*B):=by
 rw [mul_assoc,hB,←mul_assoc,hA,mul_assoc]
lemma ang_comm_J(θ φ ψ:ℝ):angMatrix θ φ ψ*J=J*angMatrix θ φ ψ:=by
 unfold angMatrix
 exact matrix_comm (matrix_comm
   (rot_neg_comm (Jtriple 2 (by decide) (by decide)).symm θ)
   (rot_comm (pair_comm 2 3 0 (by decide) (by decide)) φ))
   (rot_neg_comm (Jtriple 4 (by decide) (by decide)).symm ψ)
lemma ang_comm_R(θ φ ψ:ℝ):angMatrix θ φ ψ*R=R*angMatrix θ φ ψ:=by
 unfold angMatrix
 exact matrix_comm (matrix_comm
   (rot_neg_comm (Rtriple 2 (by decide) (by decide)).symm θ)
   (rot_comm (pair_comm 2 3 1 (by decide) (by decide)) φ))
   (rot_neg_comm (Rtriple 4 (by decide) (by decide)).symm ψ)
theorem angular_proj (k f θ φ ψ:ℝ)(v:V4)(H:project k f *ᵥ v=v):
 project k f *ᵥ angularWave θ φ ψ v=angularWave θ φ ψ v:=by
 rw [angular_matrix,Matrix.mulVec_mulVec]
 have G:project k f*angMatrix θ φ ψ=angMatrix θ φ ψ*project k f:=by
  unfold project
  simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,ang_comm_J,ang_comm_R]
 rw [G,←Matrix.mulVec_mulVec,H]

theorem angular_radial_KSE {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r)
 (θ φ ψ:ℝ)(v:V4)(hj:J *ᵥ v= -v):
 HasDerivAt (fun r=>angularWave θ φ ψ (radialWave Q g r v))
 (beta Q r • angularWave θ φ ψ (radialWave Q g r v)+
  alpha Q g r • (J *ᵥ angularWave θ φ ψ (radialWave Q g r v))) r:=by
 have Eq (r:ℝ):angMatrix θ φ ψ *ᵥ radialWave Q g r v=
   plusAmp Q g r • (angMatrix θ φ ψ *ᵥ v)-
   minusAmp Q g r • (angMatrix θ φ ψ *ᵥ (R *ᵥ v)):=by
  simp [radialWave,Matrix.mulVec_sub,Matrix.mulVec_smul]
 have Efun:(fun t:ℝ=>angularWave θ φ ψ (radialWave Q g t v))=
  (fun t:ℝ=>plusAmp Q g t • (angMatrix θ φ ψ *ᵥ v)-
     minusAmp Q g t • (angMatrix θ φ ψ *ᵥ (R *ᵥ v))):=by
    funext t;rw [angular_matrix,Eq]
 rw [Efun,angular_matrix,Eq]
 have hjA:=((plusAmp_jet (g:=g) qp rp).smul_const (angMatrix θ φ ψ *ᵥ v)).sub
   ((minusAmp_jet qp gp rp).smul_const (angMatrix θ φ ψ *ᵥ (R *ᵥ v)))
 apply hjA.congr_deriv
 have CJ:J *ᵥ (angMatrix θ φ ψ *ᵥ v)= -(angMatrix θ φ ψ *ᵥ v):=by
  rw [Matrix.mulVec_mulVec,←ang_comm_J,←Matrix.mulVec_mulVec,hj,Matrix.mulVec_neg]
 have CJR:J *ᵥ (angMatrix θ φ ψ *ᵥ (R *ᵥ v))=angMatrix θ φ ψ *ᵥ (R *ᵥ v):=by
  rw [Matrix.mulVec_mulVec,←ang_comm_J,←Matrix.mulVec_mulVec,reflected_J v hj]
 rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,CJ,CJR]
 module

def clockWave(g t:ℝ)(v:V4):V4:=Real.cos (g*t) • v+Real.sin (g*t) • (Complex.I • v)
lemma clock_phase(g t:ℝ)(v:V4):
 clockWave g t v=Complex.exp (((g*t:ℝ):ℂ)*Complex.I) • v:=by
 rw [Complex.exp_ofReal_mul_I,add_smul,mul_smul]
 unfold clockWave
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal]
lemma clock_gen(g t:ℝ)(v:V4):
 ((g:ℂ)*Complex.I) • clockWave g t v=
 g • (Real.cos (g*t) • (Complex.I • v)-Real.sin (g*t) • v):=by
 have H:Complex.I • clockWave g t v=
    Real.cos (g*t) • (Complex.I • v)-Real.sin (g*t) • v:=by
  unfold clockWave
  rw [smul_add,smul_comm Complex.I (Real.cos (g*t)),smul_comm Complex.I (Real.sin (g*t)),
     smul_smul,Complex.I_mul_I,neg_one_smul,smul_neg,sub_eq_add_neg]
 rw [←H,RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal,smul_smul]

theorem time_KSE(g t:ℝ)(v:V4):
 HasDerivAt (fun t=>clockWave g t v) (((g:ℂ)*Complex.I) • clockWave g t v) t:=by
 have Hc:=((hasDerivAt_id' t).const_mul g).cos
 have Hs:=((hasDerivAt_id' t).const_mul g).sin
 rw [clock_gen]
 unfold clockWave
 apply ((Hc.smul_const v).add (Hs.smul_const (Complex.I • v))).congr_deriv
 simp only [smul_sub,smul_smul]
 module

#print axioms theta_KSE
#print axioms phi_KSE
#print axioms psi_KSE
#print axioms angular_proj
#print axioms angular_radial_KSE
#print axioms time_KSE
end AdS5CFT4.SUSY.STUBPS
