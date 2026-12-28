import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
/-! The actual compact Lorentzian time kernel on the global AdS
center spacelike interval. Its logarithmic endpoints are handled
through true continuity of x log x, not a formal divergent Fourier
series or an omitted boundary term. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.HKLL
open Real Set MeasureTheory Filter
open scoped Interval Topology

def lo:ℝ:= -Real.pi/2
def hi:ℝ:= Real.pi/2

def sineFactor : ℕ→ℝ→ℝ
  | 0=>fun _=>0
  | k+1=>fun t=>2*sin ((2*(k:ℝ)+1)*t)-sineFactor k t

theorem factor_sin (k:ℕ)(t:ℝ):
    cos t*sineFactor k t=sin (2*(k:ℝ)*t):=by
  induction k with
  | zero=>simp [sineFactor]
  | succ k ih=>
    rw [sineFactor,mul_sub,ih]
    push_cast
    rw [show 2*((k:ℝ)+1)*t=(2*(k:ℝ)+1)*t+t by ring,
      show 2*(k:ℝ)*t=(2*(k:ℝ)+1)*t-t by ring,sin_add,sin_sub]
    ring

theorem factor_cont (k:ℕ):Continuous (sineFactor k):=by
  induction k with
  | zero=>simp [sineFactor];exact continuous_const
  | succ k ih=>simp only [sineFactor];fun_prop

def cosineIntegral (k:ℕ):ℝ:=∫t in lo..hi,cos (2*(k:ℝ)*t)
def fluxIntegral (k:ℕ):ℝ:=∫t in lo..hi,sin t*sineFactor k t

theorem cosine_zero (k:ℕ)(kp:0<k):cosineIntegral k=0:=by
  have p:0<2*(k:ℝ):=by positivity
  unfold cosineIntegral
  rw [intervalIntegral.integral_comp_mul_left _ p.ne',integral_cos]
  rw [show 2*(k:ℝ)*hi=k*Real.pi by unfold hi;ring,
    show 2*(k:ℝ)*lo= -(k*Real.pi) by unfold lo;ring,sin_neg,sin_nat_mul_pi]
  simp

theorem cosine_const:cosineIntegral 0=Real.pi:=by
  unfold cosineIntegral
  simp [lo,hi,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem flux_rec (k:ℕ):fluxIntegral (k+1)+fluxIntegral k=cosineIntegral k-cosineIntegral (k+1):=by
  have C (j:ℕ):Continuous (fun t=>sin t*sineFactor j t):=continuous_sin.mul (factor_cont j)
  have V (j:ℕ):Continuous (fun t=>cos (2*(j:ℝ)*t)):=by fun_prop
  unfold fluxIntegral cosineIntegral
  rw [←intervalIntegral.integral_add ((C (k+1)).intervalIntegrable _ _) ((C k).intervalIntegrable _ _),
    ←intervalIntegral.integral_sub ((V k).intervalIntegrable _ _) ((V (k+1)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  change sin t*sineFactor (k+1) t+sin t*sineFactor k t=
    cos (2*(k:ℝ)*t)-cos (2*((k+1:ℕ):ℝ)*t)
  rw [sineFactor]
  push_cast
  rw [show 2*(k:ℝ)*t=(2*(k:ℝ)+1)*t-t by ring,
    show 2*((k:ℝ)+1)*t=(2*(k:ℝ)+1)*t+t by ring,cos_sub,cos_add]
  ring

theorem flux_sign (k:ℕ):fluxIntegral (k+1)=(-1:ℝ)^k*Real.pi:=by
  induction k with
  | zero =>
    have H:=flux_rec 0
    rw [cosine_const,cosine_zero 1 (by decide)] at H
    have Z:fluxIntegral 0=0:=by simp [fluxIntegral,sineFactor]
    rw [Z] at H
    simpa using H
  | succ k ih=>
    have H:=flux_rec (k+1)
    rw [cosine_zero (k+1) (by omega),cosine_zero (k+1+1) (by omega),ih] at H
    rw [pow_succ]
    linarith

def cosLogIntegral (k:ℕ):ℝ:=∫t in lo..hi,log (cos t)*cos (2*(k:ℝ)*t)

theorem logCos_integrable (k:ℕ):
    IntervalIntegrable (fun t=>log (cos t)*cos (2*(k:ℝ)*t)) volume lo hi:=by
  have C:Continuous (fun t:ℝ=>cos (2*(k:ℝ)*t)):=by fun_prop
  exact intervalIntegrable_log_cos.mul_continuousOn C.continuousOn

theorem logCos_primitive_cont(k:ℕ):
    Continuous (fun t=>log (cos t)*sin (2*(k:ℝ)*t)):=by
  have E:(fun t=>log (cos t)*sin (2*(k:ℝ)*t))=
      fun t=>(cos t*log (cos t))*sineFactor k t:=by
    funext t
    rw [←factor_sin]
    ring
  rw [E]
  exact (continuous_mul_log.comp continuous_cos).mul (factor_cont k)

theorem logCos_primitive_jet (k:ℕ){t:ℝ}(ht:t∈Ioo lo hi):
    HasDerivAt (fun t=>log (cos t)*sin (2*(k:ℝ)*t))
      (2*(k:ℝ)*(log (cos t)*cos (2*(k:ℝ)*t))-sin t*sineFactor k t) t:=by
  have cp:0<cos t:=cos_pos_of_mem_Ioo (by simpa [lo,hi,neg_div] using ht)
  have S:HasDerivAt (fun y:ℝ=>sin (2*(k:ℝ)*y)) (2*(k:ℝ)*cos (2*(k:ℝ)*t)) t:=by
    convert ((hasDerivAt_id' t).const_mul (2*(k:ℝ))).sin using 1 <;>ring
  have J:=((hasDerivAt_cos t).log cp.ne').fun_mul S
  apply J.congr_deriv
  rw [←factor_sin]
  field_simp [cp.ne']
  ring

theorem logCos_fourier (k:ℕ):
    cosLogIntegral (k+1)=(-1:ℝ)^k*Real.pi/(2*((k:ℝ)+1)):=by
  let n:=k+1
  have npos:0<(n:ℝ):=by dsimp [n];positivity
  have C:Continuous (fun t=>sin t*sineFactor n t):=continuous_sin.mul (factor_cont n)
  have I:=((logCos_integrable n).const_mul (2*(n:ℝ))).sub (C.intervalIntegrable lo hi)
  have le:lo≤hi:=by unfold lo hi;linarith [Real.pi_pos]
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le
    (logCos_primitive_cont n).continuousOn (fun t ht=>logCos_primitive_jet n ht) I
  have endpoint(t:ℝ)(e:cos t=0):log (cos t)*sin (2*(n:ℝ)*t)=0:=by rw [e,log_zero,zero_mul]
  have A:cos hi=0:=by simp [hi]
  have B:cos lo=0:=by rw [lo,neg_div,cos_neg,cos_pi_div_two]
  rw [endpoint hi A,endpoint lo B,sub_zero,intervalIntegral.integral_sub
    ((logCos_integrable n).const_mul (2*(n:ℝ))) (C.intervalIntegrable lo hi),intervalIntegral.integral_const_mul] at F
  change 2*(n:ℝ)*cosLogIntegral n-fluxIntegral n=0 at F
  have J:fluxIntegral n=(-1:ℝ)^k*Real.pi:=flux_sign k
  rw [J] at F
  change cosLogIntegral n=(-1:ℝ)^k*Real.pi/(2*((k:ℝ)+1))
  apply (eq_div_iff (by positivity)).mpr
  have E:(n:ℝ)=(k:ℝ)+1:=by dsimp [n];push_cast <;>rfl
  rw [E] at F
  linarith

#print axioms factor_sin
#print axioms flux_sign
#print axioms logCos_primitive_jet
#print axioms logCos_fourier
end AdS5CFT4.Moduli.GlobalKG.HKLL
