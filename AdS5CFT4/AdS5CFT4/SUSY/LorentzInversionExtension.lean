import AdS5CFT4.SUSY.LorentzInversionIdentity
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A literal holomorphic Gamma continuation on the connected
real-part strip 0<Re d<h+1 for physical integer h≥2.
Its equality to the actually integrated real formula is
proved separately in the real convergence interval 0<d<1;
the analytic prescription at the integer does not equal the
bare pointwise dDisc integral. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open Real Filter Set
open scoped Topology

def closedComplex(k:ℕ)(d:ℂ):ℂ:=
 (Complex.Gamma (height k))^2*Complex.Gamma ((height k:ℂ)+d-1)/
 (Complex.Gamma (2*(height k:ℂ)-1)*
  Complex.Gamma ((height k:ℂ)+(1-d))*(Complex.Gamma d)^2)
def strip(k:ℕ):Set ℂ:={d|0<d.re∧d.re<height k+1}

lemma strip_open(k:ℕ):IsOpen (strip k):=by
 change IsOpen ({z:ℂ|0<z.re} ∩ {z:ℂ|z.re<height k+1})
 exact (isOpen_lt continuous_const Complex.continuous_re).inter
  (isOpen_lt Complex.continuous_re continuous_const)

lemma gamma_regular_of_pos{z:ℂ}(h:0<z.re):∀n:ℕ,z≠ -(n:ℂ):=by
 intro n hn
 have H:=congrArg Complex.re hn
 simp at H
 linarith [show 0≤(n:ℝ) by positivity]
lemma gamma_nonzero_of_pos{z:ℂ}(h:0<z.re):Complex.Gamma z≠0:=
 Complex.Gamma_ne_zero (gamma_regular_of_pos h)

lemma gamma_comp_pos{f:ℂ→ℂ}{z:ℂ}(hf:DifferentiableAt ℂ f z)(h:0<(f z).re):
 DifferentiableAt ℂ (fun t=>Complex.Gamma (f t)) z:=
 (Complex.differentiableAt_Gamma _ (gamma_regular_of_pos h)).comp z hf

theorem closed_holomorphic(k:ℕ)(hk:0<k):AnalyticOnNhd ℂ (closedComplex k) (strip k):=by
 apply DifferentiableOn.analyticOnNhd _ (strip_open k)
 intro z hz
 apply DifferentiableAt.differentiableWithinAt
 have hz':0<z.re∧z.re<height k+1:=hz
 have hA:0<((height k:ℂ)+z-1).re:=by
  simp [height]
  have K:0<(k:ℝ):=by exact_mod_cast hk
  linarith [hz'.1]
 have hB:0<((height k:ℂ)+(1-z)).re:=by
  simp;linarith [hz'.2]
 have hC:0<(2*(height k:ℂ)-1).re:=by
  simp [height,Complex.mul_re]
  linarith [show (0:ℝ)≤(k:ℝ) by positivity]
 have A:DifferentiableAt ℂ (fun z=>Complex.Gamma ((height k:ℂ)+z-1)) z:=
  gamma_comp_pos (by fun_prop) hA
 have B:DifferentiableAt ℂ (fun z=>Complex.Gamma ((height k:ℂ)+(1-z))) z:=
  gamma_comp_pos (by fun_prop) hB
 have D:DifferentiableAt ℂ Complex.Gamma z:=Complex.differentiableAt_Gamma _ (gamma_regular_of_pos hz'.1)
 have N:DifferentiableAt ℂ (fun t:ℂ=>(Complex.Gamma (height k))^2*
  Complex.Gamma ((height k:ℂ)+t-1)) z:=A.const_mul _
 have T:DifferentiableAt ℂ (fun t:ℂ=>Complex.Gamma (2*(height k:ℂ)-1)*
  Complex.Gamma ((height k:ℂ)+(1-t))*(Complex.Gamma t)^2) z:=
   (B.const_mul _).mul (D.pow 2)
 have nz:Complex.Gamma (2*(height k:ℂ)-1)*Complex.Gamma ((height k:ℂ)+(1-z))*
  (Complex.Gamma z)^2≠0:=
   mul_ne_zero (mul_ne_zero (gamma_nonzero_of_pos hC) (gamma_nonzero_of_pos hB))
     (pow_ne_zero _ (gamma_nonzero_of_pos hz'.1))
 exact N.div T nz

theorem closed_complex_real(k:ℕ)(d:ℝ):closedComplex k d=(closedCoef k d:ℂ):=by
 unfold closedComplex closedCoef alpha beta
 simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,←Complex.Gamma_ofReal,
  Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_one]

/-- Actual agreement on a real interval within the strip of
holomorphy. Hence the same explicit holomorphic function is
a continuation of the measured real inversion data. -/
theorem extension_agrees(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 closedComplex k d=(((∫z in Ioo (0:ℝ) 1,physicalKernel k d z):ℝ):ℂ):=by
 rw [closed_complex_real,actual_identity_integral k hd h1]

theorem extension_at_two(k:ℕ)(hk:0<k):AnalyticAt ℂ (closedComplex k) 2 ∧
 0<(closedComplex k 2).re:=by
 constructor
 · apply closed_holomorphic k hk
   change 0<(2:ℝ)∧(2:ℝ)<height k+1
   constructor
   · norm_num
   · unfold height;have K:0<(k:ℝ):=by exact_mod_cast hk
     linarith
 · rw [←show ((2:ℝ):ℂ)=2 from by norm_num,closed_complex_real,Complex.ofReal_re]
   exact closed_at_two_positive k hk

#print axioms closed_holomorphic
#print axioms closed_complex_real
#print axioms extension_agrees
#print axioms extension_at_two
end AdS5CFT4.SUSY.LorentzInversion
