import AdS5CFT4.Protected.GlobalTwoFormRadialTower
import AdS5CFT4.Protected.GlobalTwoFormCoexactWedge
import AdS5CFT4.Protected.GlobalTwoFormCoexactEndpoint
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.RadialTower
open Real Complex Polynomial Filter Set MeasureTheory Finset
open AdS5CFT4.Protected.GlobalTwoForm
open AdS5CFT4.Protected.GlobalTwoForm.Coexact (radial Y twoAll threeAll twoAll_scale actual_coexact_hodge wedge angularGram actual_wedge read_slot ts ss original_seed_nonzero)
open AdS5CFT4.Protected.KK.ThreeForm (Slot)
open scoped Topology Interval Polynomial Quaternion

def Qmode(l m j:ℕ):ℝ[X]:=mate ((l:ℝ)+1) m (freq l m j) (Pmode l m j)
def Freal(l m j:ℕ)(r:ℝ):ℝ:=(U l m j r-V l m j r)/2
def Hreal(l m j:ℕ)(r:ℝ):ℝ:=(U l m j r+V l m j r)/2
def Greal(l m j:ℕ)(r:ℝ):ℝ:=Real.sin r^l*Real.cos r^(m+1)*((((l:ℝ)+1-freq l m j)*(Pmode l m j).eval (Real.sin r^2)-((l:ℝ)+1+freq l m j)*(Qmode l m j).eval (Real.sin r^2))/(2*(m:ℝ)))
lemma G_relation(l m j:ℕ)(hm : 0 < m)(r:ℝ)(hr:0<r)(h1:r<π/2):
 Greal l m j r=(((l:ℝ)+1)*Freal l m j r-freq l m j*Hreal l m j r)/((m:ℝ)*bScale r):=by
 unfold Greal Freal Hreal U V Qmode wave radial bScale
 rw [pow_succ (Real.sin r) l,pow_succ (Real.cos r) m]
 field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne',(sin_positive r hr h1).ne',(cos_positive r hr h1).ne'] <;>push_cast <;>ring
lemma wave_diff(p m:ℕ)(P:ℝ[X]):Differentiable ℝ (wave p m P):=by
 unfold wave radial
 exact ((Real.differentiable_sin.pow p).mul (Real.differentiable_cos.pow m)).mul (P.differentiable.comp (Real.differentiable_sin.pow 2))
lemma Udiff(l m j:ℕ):Differentiable ℝ (U l m j):=wave_diff _ _ _
lemma Vdiff(l m j:ℕ):Differentiable ℝ (V l m j):=wave_diff _ _ _
lemma Fder(l m j:ℕ)(r:ℝ):deriv (Freal l m j) r=(deriv (U l m j) r-deriv (V l m j) r)/2:=by
 exact (((Udiff l m j r).hasDerivAt.sub (Vdiff l m j r).hasDerivAt).div_const 2).deriv
lemma Hder(l m j:ℕ)(r:ℝ):deriv (Hreal l m j) r=(deriv (U l m j) r+deriv (V l m j) r)/2:=by
 exact (((Udiff l m j r).hasDerivAt.add (Vdiff l m j r).hasDerivAt).div_const 2).deriv
theorem physical_real_rows(l m j:ℕ)(hm : 0 < m)(r:ℝ)(hr:0<r)(h1:r<π/2):
 deriv (Hreal l m j) r+((l:ℝ)+1)*Greal l m j r= -(m:ℝ)*bScale r*Freal l m j r ∧
 freq l m j*Hreal l m j r-((l:ℝ)+1)*Freal l m j r= -(m:ℝ)*bScale r*Greal l m j r ∧
 deriv (Freal l m j) r+freq l m j*Greal l m j r= -(m:ℝ)*aScale r^2/bScale r*Hreal l m j r:=by
 have T:=actual_diagonal_jets l m j hm r hr h1
 have R:=original_rows ((l:ℝ)+1) (m:ℝ) (freq l m j) (aScale r) (bScale r) (U l m j r) (V l m j r) (deriv (U l m j) r) (deriv (V l m j) r) (by exact_mod_cast hm.ne') (b_positive r hr h1).ne' (original_metric_identity r hr h1) T.1 T.2
 simp_rw [G_relation l m j hm r hr h1,Fder,Hder]
 exact R
/-- Actual Hodge star on original three-form slots. The genuine angular
exterior is `Coexact.actual_coexact_exterior`, time phase e^(iωt).
Both radial jets below are actual derivatives, not free symbols. -/
theorem actual_radial_star(l m j:ℕ)(hm : 0 < m)(r:ℝ)(hr:0<r)(h1:r<π/2)(Y0:Fin 3→ℂ)(J:Slot):
 star (aScale r) (bScale r) (threeAll Y0
 (I*(freq l m j:ℂ)*(Greal l m j r:ℂ)+I*((deriv (Freal l m j) r : ℝ) : ℂ))
 (I*(freq l m j:ℂ)*(Hreal l m j r:ℂ)+((l:ℂ)+1)*(-I*(Freal l m j r:ℂ)))
 (((deriv (Hreal l m j) r : ℝ) : ℂ)+((l:ℂ)+1)*(Greal l m j r:ℂ))) J=
 I*(m:ℂ)*twoAll Y0 (-I*(Freal l m j r:ℂ)) (Greal l m j r:ℂ) (Hreal l m j r:ℂ) J:=by
 have R:=physical_real_rows l m j hm r hr h1
 have R1: ((deriv (Hreal l m j) r : ℝ) : ℂ)+((l:ℂ)+1)*(Greal l m j r:ℂ)= -(m:ℂ)*(bScale r:ℂ)*(Freal l m j r:ℂ):=by exact_mod_cast R.1
 have R2: (freq l m j:ℂ)*(Hreal l m j r:ℂ)-((l:ℂ)+1)*(Freal l m j r:ℂ)= -(m:ℂ)*(bScale r:ℂ)*(Greal l m j r:ℂ):=by exact_mod_cast R.2.1
 have R3: ((deriv (Freal l m j) r : ℝ) : ℂ)+(freq l m j:ℂ)*(Greal l m j r:ℂ)= -(m:ℂ)*(aScale r:ℂ)^2/(bScale r:ℂ)*(Hreal l m j r:ℂ):=by exact_mod_cast R.2.2
 rw [actual_coexact_hodge _ _ (a_positive r hr h1) (b_positive r hr h1),←twoAll_scale,R1,
   show I*(freq l m j:ℂ)*(Hreal l m j r:ℂ)+((l:ℂ)+1)*(-I*(Freal l m j r:ℂ))=I*((freq l m j:ℂ)*(Hreal l m j r:ℂ)-((l:ℂ)+1)*(Freal l m j r:ℂ)) by ring,R2,
   show I*(freq l m j:ℂ)*(Greal l m j r:ℂ)+I*((deriv (Freal l m j) r : ℝ) : ℂ)=I*(((deriv (Freal l m j) r : ℝ) : ℂ)+(freq l m j:ℂ)*(Greal l m j r:ℂ)) by ring,R3]
 have ha:(aScale r:ℂ)≠0:=by exact_mod_cast (a_positive r hr h1).ne'
 have hb:(bScale r:ℂ)≠0:=by exact_mod_cast (b_positive r hr h1).ne'
 congr 1 <;>field_simp [ha,hb] <;>ring_nf <;>simp [I_sq] <;>ring
lemma G_cont(l m j:ℕ):Continuous (Greal l m j):=by
 have P:Continuous (fun r:ℝ=>(Pmode l m j).eval (Real.sin r^2)):=(Pmode l m j).differentiable.continuous.comp (Real.continuous_sin.pow 2)
 have Q:Continuous (fun r:ℝ=>(Qmode l m j).eval (Real.sin r^2)):=(Qmode l m j).differentiable.continuous.comp (Real.continuous_sin.pow 2)
 unfold Greal;fun_prop
lemma H_cont(l m j:ℕ):Continuous (Hreal l m j):= ((Udiff l m j).continuous.add (Vdiff l m j).continuous).div_const 2
theorem finite_original_wedge(l m j:ℕ)(Y0:Fin 3→ℂ):
 IntervalIntegrable (fun r=>wedge (twoAll Y0 (-I*(Freal l m j r:ℂ)) (Greal l m j r:ℂ) (Hreal l m j r:ℂ)) (twoAll Y0 (-I*(Freal l m j r:ℂ)) (Greal l m j r:ℂ) (Hreal l m j r:ℂ))) volume 0 (π/2):=by
 have Cg:=Complex.continuous_ofReal.comp (G_cont l m j)
 have Ch:=Complex.continuous_ofReal.comp (H_cont l m j)
 simp_rw [actual_wedge,conj_ofReal]
 exact (continuous_const.mul ((Cg.mul Ch).add (Ch.mul Cg))).intervalIntegrable _ _
theorem normalizable_UV_powers(l m j:ℕ)(r:ℝ):
 Freal l m j r=Real.cos r^m*(Real.sin r^(l+1)*((Pmode l m j).eval (Real.sin r^2)-(Qmode l m j).eval (Real.sin r^2))/2) ∧
 Hreal l m j r=Real.cos r^m*(Real.sin r^(l+1)*((Pmode l m j).eval (Real.sin r^2)+(Qmode l m j).eval (Real.sin r^2))/2):=by
 unfold Freal Hreal U V Qmode wave radial;constructor <;>ring
lemma read_t0(Y0:Fin 3→ℂ)(f g h:ℂ):twoAll Y0 f g h (ts 0)=Y0 0*f:=by
 unfold twoAll AdS5CFT4.Protected.GlobalTwoForm.Coexact.twoAlong
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 simp [show ts 0≠ts 1 by decide,show ts 0≠ts 2 by decide,show ts 0≠AdS5CFT4.Protected.GlobalTwoForm.Coexact.rs 1 by decide,show ts 0≠AdS5CFT4.Protected.GlobalTwoForm.Coexact.rs 2 by decide,show ts 0≠ss 1 by decide,show ts 0≠ss 2 by decide]
theorem actual_nonzero_mode(n m j:ℕ):∃r:ℝ,0<r∧r<π/2∧∃J:Slot,twoAll (Y n 1) (-I*(Freal (n+1) m j r:ℂ)) (Greal (n+1) m j r:ℂ) (Hreal (n+1) m j r:ℂ) J≠0:=by
 let l:=n+1
 let f:=fun r:ℝ=>(Pmode l m j).eval (Real.sin r^2)
 have C:Continuous f:=(Pmode l m j).differentiable.continuous.comp (Real.continuous_sin.pow 2)
 have f0:f 0=1:=by
   change (AdS5CFT4.Moduli.GlobalKG.poly ((m:ℝ)+1) l j).eval (Real.sin 0^2)=1
   rw [show Real.sin 0^2=0 by simp,←Polynomial.coeff_zero_eq_eval_zero]
   exact AdS5CFT4.Moduli.GlobalKG.normalized_mode _ _ _
 obtain ⟨ε,hε,E⟩:=(Metric.continuousAt_iff.1 (C.continuousAt (x:=(0:ℝ)))) (1/2) (by norm_num)
 let r:=min (ε/2) (π/4)
 have hr:0<r:=lt_min (by linarith) (by positivity)
 have h1:r<π/2:=lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
 have e:dist r (0:ℝ)<ε:=by rw [Real.dist_eq,sub_zero,abs_of_pos hr];exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have K:f r≠0:=by intro Z;have W:=E e;rw [f0,Z] at W;norm_num [Real.dist_eq] at W
 have T:U l m j r≠0:=by unfold U wave;exact mul_ne_zero (by unfold radial;positivity [sin_positive r hr h1,cos_positive r hr h1]) K
 refine ⟨r,hr,h1,?_⟩
 by_cases H:Freal l m j r=0
 · have h:Hreal l m j r≠0:=by intro Z;apply T;unfold Freal at H;unfold Hreal at Z;linarith
   refine ⟨ss 0,?_⟩
   rw [read_slot,original_seed_nonzero,one_mul];exact_mod_cast h
 · refine ⟨ts 0,?_⟩
   rw [read_t0,original_seed_nonzero,one_mul];exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast H)
#print axioms actual_radial_star
#print axioms finite_original_wedge
#print axioms normalizable_UV_powers
#print axioms actual_nonzero_mode
end AdS5CFT4.Protected.GlobalTwoForm.RadialTower
