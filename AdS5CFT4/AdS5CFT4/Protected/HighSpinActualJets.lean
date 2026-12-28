import AdS5CFT4.Gauge.SmoothSpacetime
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Genuine local complex-directional jets of four-dimensional
smooth scalar fields. Use the already verified real Frechet
coordinate derivatives and their commutation and product rule.
The polarization vector is independent of x. Its real/complex
linear direction derivatives will be evaluated through exact
commuting endomorphism binomial expansion. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset
open scoped BigOperators
abbrev F:=Smooth
abbrev D:=Space
abbrev OP:=Module.End ℂ F
def d(a:D):OP where
  toFun:=smoothD a
  map_add':=map_add _
  map_smul':=by
    intro c f
    rw [Algebra.smul_def,Algebra.smul_def]
    change continuum.partialD a (algebraMap ℂ F c*f)=algebraMap ℂ F c*continuum.partialD a f
    rw [continuum.leibniz,d_constant,zero_mul,zero_add]
lemma actual_d(a:D)(f:F)(x:Point):(d a f).val x=directional a f.val x:=rfl
lemma d_mul(a:D)(f g:F):d a (f*g)=d a f*g+f*d a g:=by
  change continuum.partialD a (f*g)=continuum.partialD a f*g+f*continuum.partialD a g
  rw [continuum.leibniz] <;>ring
lemma d_commute(a b:D):Commute (d a) (d b):=by
  ext f x
  exact congrFun (congrArg Subtype.val (smoothD_commutes a b f)) x
lemma d_commute_apply(a b:D)(f:F):d a (d b f)=d b (d a f):=LinearMap.congr_fun (d_commute a b).eq f
def along(z:D→ℂ):OP:=∑a:D,z a • d a
lemma along_apply(z:D→ℂ)(f:F):along z f=∑a:D,z a • d a f:=by unfold along;simp [LinearMap.sum_apply,LinearMap.smul_apply]
lemma along_commute(z:D→ℂ)(a:D):Commute (d a) (along z):=by
  unfold along
  change d a*(∑b:D,z b • d b)=(∑b:D,z b • d b)*d a
  rw [mul_sum,sum_mul]
  simp_rw [mul_smul_comm,smul_mul_assoc,(d_commute a _).eq]
lemma along_product(z:D→ℂ)(f g:F):along z (f*g)=along z f*g+f*along z g:=by
  simp_rw [along_apply,d_mul,smul_add,sum_add_distrib]
  have E(a:D):z a • (d a f*g)=(z a • d a f)*g:=by simp only [Algebra.smul_def,mul_assoc]
  have H(a:D):z a • (f*d a g)=f*(z a • d a g):=by simp only [Algebra.smul_def];ring
  simp_rw [E,H,←sum_mul,←mul_sum]
lemma along_const(z:D→ℂ)(f:F)(a:D):d a (along z f)=along z (d a f):=LinearMap.congr_fun (along_commute z a).eq f
def jet(z:D→ℂ)(k:ℕ)(f:F):F:=(along z^k) f
lemma jet_zero(z:D→ℂ)(f:F):jet z 0 f=f:=by simp [jet]
lemma jet_succ(z:D→ℂ)(k:ℕ)(f:F):jet z (k+1) f=along z (jet z k f):=by
  unfold jet;rw [pow_succ'];rfl
lemma d_jet(z:D→ℂ)(k:ℕ)(f:F)(a:D):d a (jet z k f)=jet z k (d a f):=
  LinearMap.congr_fun ((along_commute z a).pow_right k).eq f
lemma jet_linear(z:D→ℂ)(k:ℕ)(a:ℂ)(f g:F):jet z k (a • f+g)=a • jet z k f+jet z k g:=by unfold jet;simp
def wave(f:F):F:=∑a:D,d a (d a f)
lemma wave_commute(z:D→ℂ)(k:ℕ)(f:F):wave (jet z k f)=jet z k (wave f):=by
  unfold wave
  simp_rw [d_jet,jet,map_sum]
lemma wave_jet_zero(z:D→ℂ)(k:ℕ)(f:F)(hf:wave f=0):wave (jet z k f)=0:=by rw [wave_commute,hf];simp [jet]
def pstep(z:D→ℂ)(a:D)(t:ℝ):D→ℂ:=fun b=>z b+if b=a then (t:ℂ) else 0
lemma pstep_zero(z:D→ℂ)(a:D):pstep z a 0=z:=by ext b;simp [pstep]
lemma along_shift(z:D→ℂ)(a:D)(t:ℝ):along (pstep z a t)=along z+(t:ℂ) • d a:=by
  unfold along pstep
  simp_rw [add_smul,sum_add_distrib,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]
lemma commute_shift(z:D→ℂ)(a:D)(t:ℝ):Commute ((t:ℂ) • d a) (along z):=by
  change ((t:ℂ) • d a)*along z=along z*((t:ℂ) • d a)
  rw [smul_mul_assoc,mul_smul_comm,(along_commute z a).eq]
def evaluate(x:Point):F→ₗ[ℂ]ℂ where
  toFun f:=f.val x
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma eval_apply(x:Point)(f:F):evaluate x f=f.val x:=rfl
lemma polynomial_shift(z:D→ℂ)(a:D)(k:ℕ)(f:F)(x:Point)(t:ℝ):
    evaluate x (jet (pstep z a t) k f)=∑j∈range (k+1),
      ((t:ℂ)^j)*((k.choose j:ℕ):ℂ)*evaluate x (((d a)^j*along z^(k-j)) f):=by
  unfold jet
  rw [along_shift,add_comm,(commute_shift z a t).add_pow' k]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>k.choose i • (((t:ℂ) • d a)^i*along z^j)) k]
  simp_rw [smul_pow,smul_mul_assoc,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_nsmul,map_smul,smul_eq_mul,nsmul_eq_mul]
  apply sum_congr rfl;intro j hj;ring
/-- Actual arbitrary real coordinate shift in the complex polarization.
No claim that a complex displacement is a physical spacetime shift. -/
theorem jet_polar_derivative(z:D→ℂ)(a:D)(k:ℕ)(f:F)(x:Point):
    HasDerivAt (fun t:ℝ=>evaluate x (jet (pstep z a t) k f))
      ((k:ℂ)*evaluate x (jet z (k-1) (d a f))) 0:=by
  simp_rw [polynomial_shift]
  by_cases hk:k=0
  · subst k;simp;exact hasDerivAt_const _ _
  have H:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have E(j:ℕ):HasDerivAt (fun t:ℝ=>(t:ℂ)^j*(k.choose j:ℂ)*evaluate x (((d a)^j*along z^(k-j)) f))
      ((j:ℂ)*(0:ℂ)^(j-1)*(k.choose j:ℂ)*evaluate x (((d a)^j*along z^(k-j)) f)) 0:=by
    simpa using (((H.pow j).mul_const (k.choose j:ℂ)).mul_const (evaluate x (((d a)^j*along z^(k-j)) f)))
  have T:=HasDerivAt.fun_sum (u:=range (k+1)) (fun j _=>E j)
  convert T using 1
  rw [sum_eq_single 1]
  · simp only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,Nat.choose_one_right,pow_one]
    rw [show (d a*along z^(k-1)) f=jet z (k-1) (d a f) from d_jet z (k-1) f a]
  · intro j hj hj1
    by_cases J:j=0
    · simp [J]
    · have H':j-1≠0:=by omega
      simp [zero_pow H']
  · simp [hk,Nat.pos_of_ne_zero hk]
#print axioms d_commute
#print axioms wave_commute
#print axioms polynomial_shift
#print axioms jet_polar_derivative
end AdS5CFT4.Protected.HighSpin
