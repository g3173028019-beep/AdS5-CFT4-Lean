import AdS5CFT4.SUSY.STUBPSGaugino
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Independent verification of the actual radial Killing-spinor
factor of Behrndt–Chamseddine–Sabra hep-th/9807187v3 Eq.6.
The source's integral prefactor is, up to a constant, e^(−U),
since V=e^(3U); hence our radial spinor uses e^(−U) times the
two distinct sqrt(f±1) components on the J=−1 seed. We prove
pointwise membership in the original gaugino projector and the
actual real radial derivative in the source reduced gravitino
equation. No inference of the full angular/global KSE yet. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS
open AdS5CFT4.SUSY.SchurKK
abbrev V4:=Spin→ℂ

def rate (Q:Charges)(r:ℝ):ℝ:=1/r+3*Ud Q r
def alpha (Q:Charges)(g r:ℝ):ℝ:=rate Q r/(2*f Q g r)
def beta (Q:Charges)(r:ℝ):ℝ:=(1/r+Ud Q r)/2
def plusRoot (Q:Charges)(g r:ℝ):ℝ:=Real.sqrt (f Q g r+1)
def minusRoot (Q:Charges)(g r:ℝ):ℝ:=Real.sqrt (f Q g r-1)
def plusAmp (Q:Charges)(g r:ℝ):ℝ:=Real.exp (-U Q r)*plusRoot Q g r
def minusAmp (Q:Charges)(g r:ℝ):ℝ:=Real.exp (-U Q r)*minusRoot Q g r
def radialWave (Q:Charges)(g r:ℝ)(v:V4):V4:=
 plusAmp Q g r • v-minusAmp Q g r • (R *ᵥ v)

lemma f_gt_one {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):1<f Q g r:=by
 have a:=fp Q g r
 have b:=fsq Q g r
 have c:=sq_pos_of_pos (kp (Q:=Q) gp rp)
 nlinarith
lemma plus_pos (Q:Charges)(g r:ℝ):0<plusRoot Q g r:=by
 unfold plusRoot;exact Real.sqrt_pos.mpr (by linarith [fp Q g r])
lemma minus_pos {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):0<minusRoot Q g r:=by
 unfold minusRoot;exact Real.sqrt_pos.mpr (sub_pos.mpr (f_gt_one (Q:=Q) gp rp))
lemma plus_sq (Q:Charges)(g r:ℝ):(plusRoot Q g r)^2=f Q g r+1:=
 Real.sq_sqrt (by linarith [fp Q g r])
lemma minus_sq {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):(minusRoot Q g r)^2=f Q g r-1:=
 Real.sq_sqrt (sub_nonneg.mpr (f_gt_one gp rp).le)
lemma roots_product {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):
 plusRoot Q g r*minusRoot Q g r=k Q g r:=by
 have E:(plusRoot Q g r*minusRoot Q g r)^2=(k Q g r)^2:=by
  rw [mul_pow,plus_sq,minus_sq gp rp]
  nlinarith [fsq Q g r]
 have A:= (sq_eq_sq_iff_abs_eq_abs _ _).mp E
 rwa [abs_of_pos (mul_pos (plus_pos Q g r) (minus_pos gp rp)),abs_of_pos (kp gp rp)] at A
lemma amp_pairs {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r):
 k Q g r*minusAmp Q g r=(f Q g r-1)*plusAmp Q g r ∧
 k Q g r*plusAmp Q g r=(f Q g r+1)*minusAmp Q g r:=by
 unfold plusAmp minusAmp
 constructor
 · rw [←roots_product gp rp]
   calc _=Real.exp (-U Q r)*plusRoot Q g r*(minusRoot Q g r)^2:=by ring
        _=_:=by rw [minus_sq gp rp];ring
 · rw [←roots_product gp rp]
   calc _=Real.exp (-U Q r)*minusRoot Q g r*(plusRoot Q g r)^2:=by ring
        _=_:=by rw [plus_sq];ring

lemma project_real (k f:ℝ):
 project k f=(-1/f:ℝ) • (J+k • R):=by
 unfold project
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal,
   Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_one]

lemma reflected_J(v:V4)(hJ:J *ᵥ v= -v):J *ᵥ (R *ᵥ v)=R *ᵥ v:=by
 rw [Matrix.mulVec_mulVec,J_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hJ,Matrix.mulVec_neg,neg_neg]
lemma reflected_R(v:V4):R *ᵥ (R *ᵥ v)=v:=by rw [Matrix.mulVec_mulVec,R_sq,Matrix.one_mulVec]
lemma J_wave (Q:Charges)(g r:ℝ)(v:V4)(hJ:J *ᵥ v= -v):
 J *ᵥ radialWave Q g r v= -(plusAmp Q g r • v)-minusAmp Q g r • (R *ᵥ v):=by
 simp only [radialWave,Matrix.mulVec_sub,Matrix.mulVec_smul,hJ,reflected_J v hJ,smul_neg]

theorem radial_project {Q:Charges}{g r:ℝ}(gp:0<g)(rp:0<r)(v:V4)(hJ:J *ᵥ v= -v):
 project (k Q g r) (f Q g r) *ᵥ radialWave Q g r v=radialWave Q g r v:=by
 have C:(J+k Q g r • R) *ᵥ radialWave Q g r v=(-f Q g r) • radialWave Q g r v:=by
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,J_wave Q g r v hJ]
  simp only [radialWave,Matrix.mulVec_sub,Matrix.mulVec_smul,reflected_R,smul_sub,smul_smul]
  rw [(amp_pairs gp rp).1,(amp_pairs gp rp).2]
  module
 rw [project_real,Matrix.smul_mulVec,C,smul_smul]
 have E:(-1/f Q g r)*(-f Q g r)=1:=by field_simp [(fp Q g r).ne']
 rw [E,one_smul]

theorem f_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (f Q g) ((k Q g r)^2*rate Q r/f Q g r) r:=by
 have H:=(((k_jet (g:=g) qp rp).pow 2).const_add 1).sqrt
   (show 1+(k Q g r)^2≠0 by positivity)
 change HasDerivAt (fun t:ℝ=>Real.sqrt (1+(k Q g t)^2)) _ r
 apply H.congr_deriv
 unfold rate f
 simp only [Pi.pow_apply]
 field_simp [(fp Q g r).ne']
 ring

lemma plus_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (plusRoot Q g) ((rate Q r/2-alpha Q g r)*plusRoot Q g r) r:=by
 have H:=((f_jet (g:=g) qp rp).add_const 1).sqrt
  (show f Q g r+1≠0 by linarith [fp Q g r])
 change HasDerivAt (fun t:ℝ=>Real.sqrt (f Q g t+1)) _ r
 apply H.congr_deriv
 unfold alpha
 change ((k Q g r)^2*rate Q r/f Q g r)/(2*plusRoot Q g r)=_
 rw [show (k Q g r)^2=(f Q g r)^2-1 by linarith [fsq Q g r]]
 field_simp [(fp Q g r).ne',(plus_pos Q g r).ne']
 rw [plus_sq]
 ring

lemma minus_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r):
 HasDerivAt (minusRoot Q g) ((rate Q r/2+alpha Q g r)*minusRoot Q g r) r:=by
 have H:=((f_jet (g:=g) qp rp).sub_const 1).sqrt
  (sub_ne_zero.mpr (f_gt_one (Q:=Q) gp rp).ne')
 change HasDerivAt (fun t:ℝ=>Real.sqrt (f Q g t-1)) _ r
 apply H.congr_deriv
 unfold alpha
 change ((k Q g r)^2*rate Q r/f Q g r)/(2*minusRoot Q g r)=_
 rw [show (k Q g r)^2=(f Q g r)^2-1 by linarith [fsq Q g r]]
 field_simp [(fp Q g r).ne',(minus_pos (Q:=Q) gp rp).ne']
 rw [minus_sq gp rp]
 ring

lemma plusAmp_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 HasDerivAt (plusAmp Q g) ((beta Q r-alpha Q g r)*plusAmp Q g r) r:=by
 have H:=((U_jet qp rp).neg.exp).mul (plus_jet (g:=g) qp rp)
 change HasDerivAt (fun t:ℝ=>Real.exp (-U Q t)*plusRoot Q g t) _ r
 apply H.congr_deriv
 unfold beta rate plusAmp
 simp only [Pi.neg_apply]
 ring
lemma minusAmp_jet {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r):
 HasDerivAt (minusAmp Q g) ((beta Q r+alpha Q g r)*minusAmp Q g r) r:=by
 have H:=((U_jet qp rp).neg.exp).mul (minus_jet qp gp rp)
 change HasDerivAt (fun t:ℝ=>Real.exp (-U Q t)*minusRoot Q g t) _ r
 apply H.congr_deriv
 unfold beta rate minusAmp
 simp only [Pi.neg_apply]
 ring

/-- Actual reduced radial gravitino equation in the source.
J=iΓ₀; β=(1/r+U')/2 and α=(1/r+3U')/(2f). -/
theorem radial_KSE {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r)(v:V4)(hJ:J *ᵥ v= -v):
 HasDerivAt (fun r=>radialWave Q g r v)
 (beta Q r • radialWave Q g r v+alpha Q g r • (J *ᵥ radialWave Q g r v)) r:=by
 have H:=((plusAmp_jet (g:=g) qp rp).smul_const v).sub
   ((minusAmp_jet qp gp rp).smul_const (R *ᵥ v))
 change HasDerivAt (fun r=>plusAmp Q g r • v-minusAmp Q g r • (R *ᵥ v)) _ r
 apply H.congr_deriv
 rw [J_wave Q g r v hJ,radialWave]
 module

def minusSeed (u:Fin 2→ℂ):V4:=Sum.elim 0 u
lemma seed_J (u:Fin 2→ℂ):J *ᵥ minusSeed u= -minusSeed u:=by
 ext p;rcases p with p|p <;>
 simp [J,Γ,radial,minusSeed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
theorem wave_injective {Q:Charges}{g r:ℝ}(v:V4)(hJ:J *ᵥ v= -v)
 (h:radialWave Q g r v=0):v=0:=by
 have a:=congrArg (fun v:V4=>J *ᵥ v) h
 rw [J_wave Q g r v hJ,Matrix.mulVec_zero] at a
 have h0:=h
 unfold radialWave at h0
 have B:=sub_eq_zero.mp h0
 have E: -(plusAmp Q g r • v)=minusAmp Q g r • (R *ᵥ v):=sub_eq_zero.mp a
 have E2:plusAmp Q g r • v= -(plusAmp Q g r • v):=B.trans E.symm
 have Z:(2*plusAmp Q g r) • v=0:=by
  rw [mul_comm,←smul_smul,two_smul,smul_add]
  exact add_eq_zero_iff_eq_neg.mpr E2
 have n:2*plusAmp Q g r≠0:=by
  unfold plusAmp
  exact mul_ne_zero (by norm_num) (mul_ne_zero (Real.exp_pos _).ne' (plus_pos Q g r).ne')
 exact (smul_eq_zero.mp Z).resolve_left n

theorem nonzero_seed_wave {Q:Charges}{g r:ℝ}(u:Fin 2→ℂ)(hu:u≠0):
 radialWave Q g r (minusSeed u)≠0:=by
 intro h
 have E:=wave_injective (minusSeed u) (seed_J u) h
 have K:u=0:=by funext j;exact congrFun E (Sum.inr j)
 exact hu K
#print axioms radial_project
#print axioms radial_KSE
#print axioms nonzero_seed_wave
end AdS5CFT4.SUSY.STUBPS
