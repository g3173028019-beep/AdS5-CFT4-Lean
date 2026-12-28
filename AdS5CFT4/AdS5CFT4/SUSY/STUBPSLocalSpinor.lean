import AdS5CFT4.SUSY.STUBPSAngularWave

/-! One explicit nonzero local spinor family satisfying the entire
published reduced Eq.6 system on the specified spherical BPS patch:
time, radial, three angular directions, and all original tangent
gaugino variations. The original gravitino reduction and global
spin-coordinate patching are separate physical inputs. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS

lemma clock_seed_J(g t:ℝ)(v:V4)(h:J *ᵥ v= -v):
 J *ᵥ clockWave g t v= -clockWave g t v:=by
 rw [clock_phase,Matrix.mulVec_smul,h,smul_neg]
lemma radial_clock (Q:Charges)(g t r:ℝ)(v:V4):
 radialWave Q g r (clockWave g t v)=clockWave g t (radialWave Q g r v):=by
 rw [clock_phase,clock_phase]
 unfold radialWave
 simp only [Matrix.mulVec_smul,smul_sub]
 rw [smul_comm (plusAmp Q g r),smul_comm (minusAmp Q g r)]
lemma angular_clock(g t θ φ ψ:ℝ)(v:V4):
 angularWave θ φ ψ (clockWave g t v)=clockWave g t (angularWave θ φ ψ v):=by
 rw [clock_phase,clock_phase,angular_matrix,angular_matrix,Matrix.mulVec_smul]

def localWave (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):V4:=
 angularWave θ φ ψ (radialWave Q g r (clockWave g t v))
lemma local_clock (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):
 localWave Q g t r θ φ ψ v=clockWave g t (angularWave θ φ ψ (radialWave Q g r v)):=by
 rw [localWave,radial_clock,angular_clock]

theorem local_time (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun t=>localWave Q g t r θ φ ψ v) (((g:ℂ)*Complex.I) • localWave Q g t r θ φ ψ v) t:=by
 simp_rw [local_clock]
 exact time_KSE _ _ _
theorem local_radial {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r)
 (t θ φ ψ:ℝ)(v:V4)(hj:J *ᵥ v= -v):
 HasDerivAt (fun r=>localWave Q g t r θ φ ψ v)
 (beta Q r • localWave Q g t r θ φ ψ v+alpha Q g r • (J *ᵥ localWave Q g t r θ φ ψ v)) r:=
 angular_radial_KSE qp gp rp θ φ ψ _ (clock_seed_J g t v hj)
theorem local_theta (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun θ=>localWave Q g t r θ φ ψ v)
 ((1/2:ℝ) • ((-Aang) *ᵥ localWave Q g t r θ φ ψ v)) θ:=theta_KSE _ _ _ _
theorem local_phi (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun φ=>localWave Q g t r θ φ ψ v)
 ((1/2:ℝ) • ((Real.cos θ • Bang-Real.sin θ • Dang) *ᵥ localWave Q g t r θ φ ψ v)) φ:=phi_KSE _ _ _ _
theorem local_psi (Q:Charges)(g t r θ φ ψ:ℝ)(v:V4):
 HasDerivAt (fun ψ=>localWave Q g t r θ φ ψ v)
 ((1/2:ℝ) • ((-(Real.cos θ • Cang+Real.sin θ • Eang)) *ᵥ localWave Q g t r θ φ ψ v)) ψ:=psi_KSE _ _ _ _

theorem local_projection {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r)
 (t θ φ ψ:ℝ)(v:V4)(hj:J *ᵥ v= -v):
 project (k Q g r) (f Q g r) *ᵥ localWave Q g t r θ φ ψ v=localWave Q g t r θ φ ψ v:=
 angular_proj _ _ θ φ ψ _ (radial_project gp rp _ (clock_seed_J g t v hj))
theorem local_gaugino {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r)
 (t θ φ ψ:ℝ)(v:V4)(hj:J *ᵥ v= -v)(d:Fin 3→ℝ)(hd:tangent d):
 rawGaugino Q g r d *ᵥ localWave Q g t r θ φ ψ v=0:=
 gaugino_from_projection qp rp _ (local_projection gp rp t θ φ ψ v hj) d hd

lemma rot_inverse(A:M)(sq:A*A= -1)(t:ℝ):rot (-A) t*rot A t=1:=by
 unfold rot
 simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,one_mul,mul_one,neg_mul,
    sq,neg_neg,smul_neg]
 calc
  _=((Real.cos (t/2))^2+(Real.sin (t/2))^2) • (1:M):=by
   rw [add_smul,pow_two,pow_two]
   module
  _=_:=by rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
lemma rot_zero(A:M)(sq:A*A= -1)(t:ℝ)(v:V4)(h:rot A t *ᵥ v=0):v=0:=by
 have h0:=congrArg (fun w:V4=>rot (-A) t *ᵥ w) h
 rwa [Matrix.mulVec_mulVec,rot_inverse A sq,Matrix.one_mulVec,Matrix.mulVec_zero] at h0
lemma angular_zero(θ φ ψ:ℝ)(v:V4)(h:angularWave θ φ ψ v=0):v=0:=by
 unfold angularWave at h
 exact rot_zero _ (rot_neg_sq Cang_sq) ψ _
  (rot_zero _ Bang_sq φ _ (rot_zero _ (rot_neg_sq Aang_sq) θ _ h))
theorem local_nonzero {Q:Charges}{g r:ℝ}(t θ φ ψ:ℝ)(v:V4)(hj:J *ᵥ v= -v)(hv:v≠0):
 localWave Q g t r θ φ ψ v≠0:=by
 intro h
 have H:=angular_zero θ φ ψ _ h
 have G:=wave_injective (clockWave g t v) (clock_seed_J g t v hj) H
 rw [clock_phase] at G
 exact hv ((smul_eq_zero.mp G).resolve_left (Complex.exp_ne_zero _))
#print axioms local_time
#print axioms local_radial
#print axioms local_theta
#print axioms local_phi
#print axioms local_psi
#print axioms local_gaugino
#print axioms local_nonzero
end AdS5CFT4.SUSY.STUBPS
