import AdS5CFT4.SUSY.DyonChiral
import AdS5CFT4.Moduli.SU2MonopoleReducedDyon

/-! Gaugino supersymmetry of the actual Julia–Zee radial tensor
sector already derived by Moduli: the independent analytic PS
K,H profiles, B=−c Dφ and E=s Dφ. We compose those original
tensors with the true 4+6 Clifford variation. No full Cartesian
dyon PDE or magnetic-charge>1 moduli space follows from this
selected radial calculation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Dyon
open AdS5CFT4.Moduli.SU2Monopole
open AdS5CFT4.Moduli.D3BornInfeld (Vec)

def variation(v c s r:ℝ)(n:Vec)(a:Fin 3):M32:=
 ∑ i:Fin 3,(((dyonE v c s r n i a:ℝ):ℂ) • (T*spatialΓ i)+
    ((baseB (v*c) r n i a:ℝ):ℂ) • cycΓ i+
    ((dyonD v c r n i a:ℝ):ℂ) • (spatialΓ i*H))

theorem actual_factor {v c s r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r)(n:Vec)(nn:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(a:Fin 3):
 variation v c s r n a=
 (∑i:Fin 3,(dyonD v c r n i a:ℂ) • (spatialΓ i*H))*(1-dyonP s c):=by
 unfold variation
 rw [reduced_dyon_BPS vp cp rp n nn]
 calc
  _=∑i:Fin 3,(dyonD v c r n i a:ℂ) • reducedSpin s c i:=by
   apply Finset.sum_congr rfl;intro i hi
   simp only [dyonE,Complex.ofReal_mul,Complex.ofReal_neg,reducedSpin,smul_add,smul_sub,smul_smul,neg_smul]
   rw [mul_comm (s:ℂ),neg_mul,mul_comm (c:ℂ),neg_smul,sub_eq_add_neg]
  _=_:=by simp [variation_factor,smul_mul_assoc,Finset.sum_mul]

lemma radial_unit:AdS5CFT4.Moduli.D3BornInfeld.sq (basis 0)=1:=by
 norm_num [basis,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,AdS5CFT4.Moduli.D3BornInfeld.dot]
lemma PSK_strict {v r:ℝ}(vp:0<v)(rp:0<r):PSK v r<1:=by
 unfold PSK
 exact (div_lt_one (Real.sinh_pos_iff.mpr (mul_pos vp rp))).mpr
  (Real.self_lt_sinh_iff.mpr (mul_pos vp rp))
def gradAxis(v c r:ℝ):ℝ:=(1-PSK (v*c) r^2)/r^2/c
lemma gradAxis_pos {v c r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r):0<gradAxis v c r:=by
 have kp:=PSK_pos (mul_pos vp cp) rp
 have kl:=PSK_strict (mul_pos vp cp) rp
 have k2:(PSK (v*c) r)^2<1:=by nlinarith [mul_pos (sub_pos.mpr kl) (show 0<1+PSK (v*c) r by positivity)]
 exact div_pos (div_pos (sub_pos.mpr k2) (sq_pos_of_pos rp)) cp

lemma axis_gradient(v c r:ℝ)(rp:0<r)(i:Fin 3):
 dyonD v c r (basis 0) i 0=if i=0 then gradAxis v c r else 0:=by
 unfold dyonD gradAxis
 rw [baseD_tensor rp _ radial_unit]
 fin_cases i <;>norm_num [radialTensor,basis,δ]
theorem axis_variation {v c s r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r):
 variation v c s r (basis 0) 0=
 (gradAxis v c r:ℂ) • ((X*H)*(1-dyonP s c)):=by
 rw [actual_factor vp cp rp _ radial_unit]
 simp [axis_gradient v c r rp,Fin.sum_univ_three,spatialΓ,smul_mul_assoc]

theorem actual_projection_axis {v c s r:ℝ}(vp:0<v)(cp:0<c)(rp:0<r)(ε:V32):
 (∀a:Fin 3,variation v c s r (basis 0) a *ᵥ ε=0) ↔ dyonP s c *ᵥ ε=ε:=by
 constructor
 · intro Hvar
   have h:=Hvar 0
   rw [axis_variation vp cp rp,Matrix.smul_mulVec,←Matrix.mulVec_mulVec] at h
   have nz:(gradAxis v c r:ℂ)≠0:=by exact_mod_cast (gradAxis_pos vp cp rp).ne'
   have k:= (smul_eq_zero.mp h).resolve_left nz
   have z:=congrArg (fun w:V32=>(X*H) *ᵥ w) k
   rw [Matrix.mulVec_mulVec,spatial_pair_sq 1 4 (by decide) (by decide) (by decide),
     Matrix.neg_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero,neg_eq_zero,
     Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at z
   exact z.symm
 · intro h a
   rw [actual_factor vp cp rp _ radial_unit,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,
     Matrix.one_mulVec,h,sub_self,Matrix.mulVec_zero]

def actualPreserves(v c s:ℝ)(ε:MWfixed):Prop:=
 ∀ r:ℝ,0<r→∀n:Vec,AdS5CFT4.Moduli.D3BornInfeld.sq n=1→∀a:Fin 3,variation v c s r n a *ᵥ left ε.val=0
theorem actual_projection {v c s:ℝ}(vp:0<v)(cp:0<c)(ε:MWfixed):
 actualPreserves v c s ε↔ε∈preserved s c:=by
 unfold actualPreserves
 rw [preserved_full]
 constructor
 · intro G
   exact (actual_projection_axis vp cp (show 0<(1:ℝ) by norm_num) _).mp
       (G 1 (by norm_num) _ radial_unit)
 · intro h r rp n nn a
   rw [actual_factor vp cp rp n nn,←Matrix.mulVec_mulVec,Matrix.sub_mulVec,
     Matrix.one_mulVec,h,sub_self,Matrix.mulVec_zero]

theorem actual_half_count {v c s:ℝ}(vp:0<v)(cp:0<c)(u:c^2+s^2=1):
 Module.finrank ℝ (preserved s c)=8 ∧
 (∀ε:MWfixed,actualPreserves v c s ε↔ε∈preserved s c):=by
 exact ⟨selected_real_dimension s c (by linarith),fun ε=>actual_projection vp cp ε⟩
#print axioms actual_projection
#print axioms actual_half_count
end AdS5CFT4.SUSY.IIBSpin.Dyon
