import AdS5CFT4.Protected.HopfDilatinoAmbientPauli
import AdS5CFT4.Protected.RoundFiveCartesian
noncomputable section
namespace AdS5CFT4.Protected.HopfAmbient
open AdS5CFT4.SUSY.SphereSpin AdS5CFT4.Protected.RoundFive Matrix Finset MeasureTheory Set
open scoped Classical ComplexConjugate
local notation "inn" => AdS5CFT4.SUSY.SphereSpin.inner
lemma real_unit(s:S):inn (real6 s) (real6 s)=1:=by
 have E:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 3=>ℂ) s.val
 rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at E
 simp [Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_three] at E
 unfold AdS5CFT4.SUSY.SphereSpin.inner real6
 norm_num [Fin.sum_univ_six]
 exact_mod_cast (show (s.val 0).re*(s.val 0).re+(s.val 0).im*(s.val 0).im+(s.val 1).re*(s.val 1).re+(s.val 1).im*(s.val 1).im+(s.val 2).re*(s.val 2).re+(s.val 2).im*(s.val 2).im=1 by nlinarith [E])
lemma harmonic_sq(v:Vec):mean (fun s=>harmonic v s^2)=scalar v v/6:=by
 simp_rw [←represented]
 rw [powerMean (RoundFive.left v) (RoundFive.right v) 1]
 have E:=plane_pair v v
 norm_num [radialMultiplier]
 linear_combination E/3
lemma scalar_add_sq(v w:Vec):scalar (v+w) (v+w)=scalar v v+2*scalar v w+scalar w w:=by
 unfold RoundFive.scalar;simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
 rw [show (∑i:Fin 6,w i*v i)=∑i:Fin 6,v i*w i by simp [mul_comm]];ring
lemma harmonic_cont(v:Vec):Continuous (harmonic v):=by
 rw [show harmonic v=mixedField (RoundFive.left v) (RoundFive.right v) by funext s;exact (represented v s).symm]
 exact mixContinuous _ _
lemma harmonic_add_ground(v w:Vec)(s:S):harmonic (v+w) s=harmonic v s+harmonic w s:=by
 simp [harmonic,RoundFive.scalar,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma mean_add_ground(f g:S→ℂ)(hf:Continuous f)(hg:Continuous g):mean (fun s=>f s+g s)=mean f+mean g:=by
 unfold mean
 rw [integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))];ring
lemma actual_covariance(v w:Vec):mean (fun s=>harmonic v s*harmonic w s)=RoundFive.scalar v w/6:=by
 have H:=harmonic_sq (v+w)
 have E(s:S):harmonic (v+w) s^2=(harmonic v s^2+2*(harmonic v s*harmonic w s))+harmonic w s^2:=by rw [harmonic_add_ground];ring
 have f:Continuous (fun s=>harmonic v s^2):=(harmonic_cont v).pow 2
 have g:Continuous (fun s=>harmonic v s*harmonic w s):=(harmonic_cont v).mul (harmonic_cont w)
 have h:Continuous (fun s=>harmonic w s^2):=(harmonic_cont w).pow 2
 have G:Continuous (fun s=>2*(harmonic v s*harmonic w s)):=continuous_const.mul g
 rw [show (fun s=>harmonic (v+w) s^2)=fun s=>(harmonic v s^2+2*(harmonic v s*harmonic w s))+harmonic w s^2 from funext E] at H
 have H1:mean (fun s=>(harmonic v s^2+2*(harmonic v s*harmonic w s))+harmonic w s^2)=mean (fun s=>harmonic v s^2+2*(harmonic v s*harmonic w s))+mean (fun s=>harmonic w s^2):=mean_add_ground _ _ (f.add G) h
 have H2:mean (fun s=>harmonic v s^2+2*(harmonic v s*harmonic w s))=mean (fun s=>harmonic v s^2)+mean (fun s=>2*(harmonic v s*harmonic w s)):=mean_add_ground _ _ f G
 rw [H1,H2,mean_smul,harmonic_sq,harmonic_sq,scalar_add_sq] at H
 linear_combination H/2
lemma hAxis(i:Fin 6)(s:S):harmonic (axis i) s=real6 s i:=by simp [harmonic,RoundFive.scalar,axis,ite_mul]
lemma scalarAxis(i j:Fin 6):scalar (axis i) (axis j)=if i=j then 1 else 0:=by simp [RoundFive.scalar,axis,ite_mul,eq_comm]
theorem actual_real_second(i j:Fin 6):mean (fun s=>real6 s i*real6 s j)=if i=j then (1:ℂ)/6 else 0:=by
 have E:=actual_covariance (axis i) (axis j)
 simp_rw [hAxis,scalarAxis] at E
 by_cases H:i=j <;>simpa [H] using E
lemma mean_const(c:ℂ):mean (fun _=>c)=c:=by
 rw [show (fun _:S=>c)=(fun _=>c*(1:ℂ)) by simp,mean_smul];unfold mean;rw [sphere_volume]
 field_simp [show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
def average(F:S→Mat6):Mat6:=fun a b=>mean (fun s=>F s a b)
def coef(i j:Fin 6):Mat6:=Complex.I • (γ i*(orient j • γ (mate j)))
lemma true_tau_sum(x:Vec):T x=∑i:Fin 6,∑j:Fin 6,(x i*x j) • coef i j:=by
 unfold T coef;rw [expanded_pair]
 simp_rw [Finset.smul_sum,smul_smul];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [mul_comm Complex.I]
lemma generic_affine_entry {X Y M:Type*}[Fintype X][Fintype Y][Fintype M][DecidableEq M]
 (B D:Matrix M M ℂ)(c:X→Y→Matrix M M ℂ)(f:X→Y→ℂ)(a b:M):
 (B*(∑i:X,∑j:Y,f i j • c i j)+D) a b=(∑i:X,∑j:Y,(B*c i j) a b*f i j)+D a b:=by
 rw [Finset.mul_sum];simp_rw [Finset.mul_sum,mul_smul_comm]
 simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
 congr 1;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma coord_cont(i:Fin 6):Continuous (fun s:S=>real6 s i):=by
 rw [show (fun s:S=>real6 s i)=harmonic (axis i) from funext (fun s=>(hAxis i s).symm)]
 exact harmonic_cont _
lemma delta_sum(f:Fin 6→Fin 6→ℂ):(∑i:Fin 6,∑j:Fin 6,f i j*(if i=j then (1:ℂ)/6 else 0))=(1/6:ℂ)*(∑i:Fin 6,f i i):=by
 have H(i:Fin 6):(∑j:Fin 6,f i j*(if i=j then (1:ℂ)/6 else 0))=(1/6:ℂ)*f i i:=by simp [mul_ite,mul_zero,eq_comm,mul_comm]
 simp_rw [H,←Finset.mul_sum]
theorem actual_affine_average(B D:Mat6):average (fun s=>B*T (real6 s)+D)=(Complex.I/3) • (B*C)+D:=by
 apply Matrix.ext;intro a b
 let f(i j:Fin 6)(s:S):ℂ:=(B*coef i j) a b*(real6 s i*real6 s j)
 have cf(i j:Fin 6):Continuous (f i j):=continuous_const.mul ((coord_cont i).mul (coord_cont j))
 have H(s:S):(B*T (real6 s)+D) a b=(∑i:Fin 6,∑j:Fin 6,f i j s)+D a b:=by
   rw [true_tau_sum];exact generic_affine_entry B D coef (fun i j=>real6 s i*real6 s j) a b
 change mean (fun s=>(B*T (real6 s)+D) a b)=_
 simp_rw [H]
 rw [mean_add_ground _ _ (continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>cf i j) continuous_const,mean_const,mean_sum _ _ (fun i _=>continuous_finsetSum _ fun j _=>cf i j)]
 have E(i:Fin 6):mean (fun s=>∑j:Fin 6,f i j s)=∑j:Fin 6,(B*coef i j) a b*(if i=j then (1:ℂ)/6 else 0):=by
   rw [mean_sum _ _ (fun j _=>cf i j)];unfold f;simp_rw [mean_smul,actual_real_second]
 simp_rw [E];rw [delta_sum]
 have Q:(∑i:Fin 6,B*coef i i)=(2*Complex.I) • (B*C):=by
   rw [←Finset.mul_sum];unfold coef
   rw [←Finset.smul_sum,sum_pair,smul_smul,mul_smul_comm];congr 1;ring
 have U:=congrArg (fun M:Mat6=>M a b) Q
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at U
 rw [U];simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
theorem actual_heavy_projection:average (fun s=>R (real6 s))=(1/24:ℂ) • (Complex.I • (C*C)+(3*Complex.I) • (1:Mat6)-(4:ℂ) • C):=by
 let B:Mat6:=(1/8:ℂ) • (Complex.I • (1:Mat6)+C)
 let D:Mat6:=(1/8:ℂ) • (Complex.I • (1:Mat6)-C)
 have E(s:S):R (real6 s)=B*T (real6 s)+D:=by
   rw [heavy_linear _ (real_unit s)];unfold B D
   simp only [smul_mul_assoc,add_mul,one_mul];module
 simp_rw [E];rw [actual_affine_average];unfold B D
 simp only [smul_mul_assoc,smul_smul,add_mul,one_mul,smul_add]
 ext a b
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring_nf
 rw [Complex.I_sq]
 ring
lemma gamma5H(i:Fin 5):(AdS5CFT4.SUSY.SchurKK.Γ i)ᴴ=AdS5CFT4.SUSY.SchurKK.Γ i:=by
 open AdS5CFT4.SUSY.SchurKK in
 fin_cases i <;>ext a b <;>rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [Γ,radial,off,fourth,sig,AdS5CFT4.SUSY.pauli,Matrix.conjTranspose_apply,Matrix.one_apply]
lemma gamma6H(i:Fin 6):(γ i)ᴴ=γ i:=by
 refine Fin.lastCases ?_ (fun j=>?_) i
 · rw [gamma_last];ext a b;rcases a with a|a <;>rcases b with b|b <;>simp [sixth,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm]
   all_goals by_cases H:a=b <;>simp [H]
 · rw [gamma_cast];ext a b;rcases a with a|a <;>rcases b with b|b <;>
     simp [AdS5CFT4.SUSY.SphereSpin.lift,Matrix.conjTranspose_apply,show ∀a b,star (AdS5CFT4.SUSY.SchurKK.Γ j b a)=AdS5CFT4.SUSY.SchurKK.Γ j a b from fun a b=>congrFun (congrFun (gamma5H j) a) b]
lemma real_star(s:S)(i:Fin 6):star (real6 s i)=real6 s i:=by fin_cases i <;>simp [real6]
lemma actual_normal_hermitian(s:S):(slash (real6 s))ᴴ=slash (real6 s):=by unfold slash;simp_rw [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,gamma6H,real_star]
theorem actual_normal_unitary(s:S):(slash (real6 s))ᴴ*slash (real6 s)=1:=by rw [actual_normal_hermitian,slashUnit _ (real_unit s)]
theorem actual_light_projection:average (fun s=>(slash (real6 s))ᴴ*R (real6 s)*slash (real6 s))=(-Complex.I/24) • (C*C+(3:ℂ) • (1:Mat6)):=by
 let B:Mat6:=(1/8:ℂ) • (-C-(3*Complex.I) • (1:Mat6))
 let D:Mat6:=(1/8:ℂ) • (-C-Complex.I • (1:Mat6))
 have E(s:S):(slash (real6 s))ᴴ*R (real6 s)*slash (real6 s)=B*T (real6 s)+D:=by
   rw [actual_normal_hermitian,light_linear _ (real_unit s)];unfold B D
   simp only [smul_mul_assoc,sub_mul,neg_mul,one_mul];module
 simp_rw [E];rw [actual_affine_average];unfold B D
 simp only [smul_mul_assoc,smul_smul,sub_mul,neg_mul,one_mul,smul_sub,smul_neg]
 ext a b
 simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,smul_eq_mul]
 ring_nf
 rw [Complex.I_sq]
 ring
theorem actual_charge_light(x:Vec)(h:inn x x=1):slash x*((Complex.I/2) • T x+(1/2:ℂ) • hor x)*slash x=(1/2:ℂ) • C:=by
 unfold hor
 simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,conjC x h,conjT x h];module
lemma charge_heavy(x:Vec):(-Complex.I/2) • T x+(1/2:ℂ) • hor x=(1/2:ℂ) • C:=by unfold hor;module
#print axioms actual_real_second
#print axioms actual_affine_average
#print axioms actual_heavy_projection
#print axioms actual_light_projection
#print axioms actual_charge_light
end AdS5CFT4.Protected.HopfAmbient
