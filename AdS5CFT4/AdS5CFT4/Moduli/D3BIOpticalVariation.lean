import AdS5CFT4.Moduli.D3BIOpenMetric

/-! Actual differential constitutive equations from the independently
measured DBI quadratic action. The constant E·B topological term is
retained in D,H; it cancels from the linear equations via Bianchi,
not by discarding a physical term in the Hessian. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld.Optics
open Real

def alpha(e b:ℝ):ℝ:=B b/A e
def electricTensor(r:ℝ)(v:Vec):Vec:=![v 0,v 1,r*v 2]
def magneticTensor(r:ℝ)(v:Vec):Vec:=![v 0,v 1,r⁻¹*v 2]
def displacementLin(e b:ℝ)(p q:Vec):Vec:=electricTensor (alpha e b) p+(e*b) • q
def magneticLin(e b:ℝ)(p q:Vec):Vec:=magneticTensor (alpha e b) q-(e*b) • p

theorem alpha_pos {e b:ℝ}(ep:0<A e):0<alpha e b:=by
  unfold alpha B;positivity
theorem alpha_ge_one {e b:ℝ}(ep:0<A e):1≤alpha e b:=by
  unfold alpha
  apply (le_div_iff₀ ep).mpr
  unfold A B;nlinarith [sq_nonneg e,sq_nonneg b]

theorem actual_electric_line(e b:ℝ)(p q w:Vec)(s:ℝ):
    quadraticForm e b (path p w s) q=quadraticForm e b p q+
      2*s*dot (displacementLin e b p q) w+s^2*(perpSq w+alpha e b*(w 2)^2):=by
  simp [quadraticForm,perpSq,alpha,displacementLin,electricTensor,dot,path,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_magnetic_line {e b:ℝ}(ep:0<A e)(p q w:Vec)(s:ℝ):
    quadraticForm e b p (path q w s)=quadraticForm e b p q-
      2*s*dot (magneticLin e b p q) w-s^2*(perpSq w+(alpha e b)⁻¹*(w 2)^2):=by
  have bp:0<B b:=by unfold B;positivity
  have eq:(alpha e b)⁻¹=A e/B b:=by unfold alpha;field_simp [ep.ne',bp.ne']
  unfold magneticLin magneticTensor
  simp [quadraticForm,perpSq,dot,path,eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_optical_electric_derivative {e b:ℝ}(ep:0<A e)(p q w:Vec):
    HasDerivAt (fun s:ℝ=>quadraticOpen e b (path p w s) q)
      (dot (displacementLin e b p q) w/Real.sqrt (A e*B b)) 0:=by
  have bp:0<B b:=by unfold B;positivity
  have sp:0<Real.sqrt (A e*B b):=Real.sqrt_pos.2 (mul_pos ep bp)
  have E:(fun s:ℝ=>quadraticOpen e b (path p w s) q)=
    fun s:ℝ=>(quadraticForm e b p q+2*s*dot (displacementLin e b p q) w+
       s^2*(perpSq w+alpha e b*(w 2)^2))/(2*Real.sqrt (A e*B b)):=by
    funext s;rw [physical_open_hessian_coeff ep,actual_electric_line]
  rw [E]
  have P:=((hasDerivAt_id (0:ℝ)).const_mul (2*dot (displacementLin e b p q) w)).const_add (quadraticForm e b p q)
  have Q:=(hasDerivAt_pow 2 (0:ℝ)).const_mul (perpSq w+alpha e b*(w 2)^2)
  convert (P.fun_add Q).div_const (2*Real.sqrt (A e*B b)) using 1
  · funext t;simp only [id_eq];ring
  · norm_num [id_eq]
    ring

theorem actual_optical_magnetic_derivative {e b:ℝ}(ep:0<A e)(p q w:Vec):
    HasDerivAt (fun s:ℝ=>quadraticOpen e b p (path q w s))
      (-(dot (magneticLin e b p q) w)/Real.sqrt (A e*B b)) 0:=by
  have E:(fun s:ℝ=>quadraticOpen e b p (path q w s))=
    fun s:ℝ=>(quadraticForm e b p q-2*s*dot (magneticLin e b p q) w-
       s^2*(perpSq w+(alpha e b)⁻¹*(w 2)^2))/(2*Real.sqrt (A e*B b)):=by
    funext s;rw [physical_open_hessian_coeff ep,actual_magnetic_line ep]
  rw [E]
  have P:=((hasDerivAt_id (0:ℝ)).const_mul (2*dot (magneticLin e b p q) w)).const_sub (quadraticForm e b p q)
  have Q:=(hasDerivAt_pow 2 (0:ℝ)).const_mul (perpSq w+(alpha e b)⁻¹*(w 2)^2)
  convert (P.fun_sub Q).div_const (2*Real.sqrt (A e*B b)) using 1
  · funext t;simp only [id_eq];ring
  · norm_num [id_eq]
    ring

#print axioms actual_optical_electric_derivative
#print axioms actual_optical_magnetic_derivative
end AdS5CFT4.Moduli.D3BornInfeld.Optics
