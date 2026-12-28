import AdS5CFT4.Perturbative.KonishiRealPeriods

/-! # Quartic mirror denominators without complex-contour assumptions

The paired moving poles factor into two real shifted Lorentzians. The odd
numerator requires their *difference*: the individual logarithmic
primitives grow, while the log of the ratio tends to zero at both ends.
Thus the full quartic period has no missing principal-value residue. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Konishi
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false
def logPair (a h q : ℝ) :=(log (lor a h q)-log (lor (-a) h q))/2
def oddPair (a h q : ℝ) :=(q-a)/lor a h q-(q+a)/lor (-a) h q
theorem logjet {h : ℝ} (H : 0<h) (a q : ℝ) : HasDerivAt (logPair a h) (oddPair a h q) q:=by
  have L (b : ℝ) := (((((hasDerivAt_id q).sub_const b).pow 2).add_const (h^2)).log (lor_pos b q H).ne')
  apply (((L a).sub (L (-a))).div_const 2).congr_deriv
  simp only [oddPair,lor,Pi.pow_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,one_mul,mul_one,sub_neg_eq_add];ring

theorem log_far {h : ℝ} (H : 0<h) (a : ℝ) {L : Filter ℝ} (I : Tendsto (fun q : ℝ=>q⁻¹) L (𝓝 0)) (D : ∀ᶠ q in L,q≠0) :
    Tendsto (logPair a h) L (𝓝 0):=by
  have C : ContinuousAt (fun z : ℝ=> log (((1-a*z)^2+(h*z)^2)/((1+a*z)^2+(h*z)^2))/2) 0:=by
    fun_prop (disch:=norm_num)
  have Z:=C.tendsto.comp I
  simp only [mul_zero,sub_zero,zero_pow (by decide:2≠0),add_zero,one_pow,div_one,log_one,zero_div] at Z
  apply Z.congr';filter_upwards [D] with q Q
  unfold logPair;rw [←log_div (lor_pos a q H).ne' (lor_pos (-a) q H).ne']
  apply congrArg (fun z:ℝ=>log z/2)
  change ((1-a*q⁻¹)^2+(h*q⁻¹)^2)/((1+a*q⁻¹)^2+(h*q⁻¹)^2)=_
  simp only [lor,sub_neg_eq_add];field_simp [Q] <;> ring

theorem odd_period {h : ℝ} (H : 0<h) (a : ℝ) : Period (oddPair a h) 0:=by
  have C : Continuous (oddPair a h):=by unfold oddPair lor;fun_prop (disch:=intro t;positivity)
  have L:=log_far H a (tendsto_inv_atBot_zero (𝕜:=ℝ)) (eventually_lt_atBot (0:ℝ) |>.mono (fun _ h=>h.ne))
  have R:=log_far H a (tendsto_inv_atTop_zero (𝕜:=ℝ)) (eventually_gt_atTop (0:ℝ) |>.mono (fun _ h=>h.ne'))
  simpa using byPrimitive C (logjet H a) L R

def quart (h x : ℝ) :=9*x^2+6*(3*h^2-1)*x+(3*h^2+1)^2
def scaledQuart (a h C F q : ℝ) :=(C*q^2+F)/(9*(lor a h q*lor (-a) h q))
theorem factor_quart (a : ℝ) (A : 3*a^2=1) (h q : ℝ) : quart h (q^2)=9*(lor a h q*lor (-a) h q):=by
  unfold quart lor;grobner

theorem quart_pos {h : ℝ} (H : 0<h) (q : ℝ) : 0<quart h (q^2):=by
  let a:=Real.sqrt (1/3)
  have A : 3*a^2=1:=by dsimp [a];rw [sq_sqrt (by positivity)];norm_num
  rw [factor_quart a A];exact mul_pos (by norm_num) (mul_pos (lor_pos _ _ H) (lor_pos _ _ H))

theorem quart_read {h : ℝ} (H : 0<h) (C b : ℝ) :
    Period (fun q=>(C*q^2+b)/quart h (q^2)) ((C+b/(1/3+h^2))/(36*h)):=by
  let a:=Real.sqrt (1/3)
  have A : 3*a^2=1:=by dsimp [a];rw [sq_sqrt (by positivity)];norm_num
  have N : a≠0:=by dsimp [a];positivity
  let w:=a^2+h^2
  have W : w≠0:=by dsimp [w];positivity
  have F:=(((shifted H a).add (shifted H (-a))).scale ((C+b/w)/36)).add
    ((odd_period H a).scale ((C-b/w)/(36*a)))
  apply F.congr
  · intro q;rw [factor_quart a A];unfold oddPair;simp only [lor,sub_neg_eq_add]
    have T : (q-a)^2+h^2≠0:=(lor_pos a q H).ne'
    have U : (q+a)^2+h^2≠0:=by positivity
    dsimp [w];field_simp [T,U,N,show a^2+h^2≠0 from W];ring
  · dsimp [w];rw [show a^2=1/3 by linarith];ring

end AdS5CFT4.Perturbative.Konishi
#print axioms AdS5CFT4.Perturbative.Konishi.quart_read
