import AdS5CFT4.Gauge.LightconeGaussSeries
import AdS5CFT4.Gauge.ROpticalSeriesEquation
/-! Actual coefficientwise Gauss identity after constructing the analytic
lightlike mode inside |z|<1, including its endpoint z=1/2. Unlike the
optical homogeneous Maxwell mode the coefficient C is not 1+A+B. -/
noncomputable section
namespace AdS5CFT4.Gauge.Lightcone
open Complex Filter
open AdS5CFT4.Gauge.ROptics.Source (wave derivC shift)
open scoped Topology

theorem recurrence {w:ℝ}(wp:0<w)(n:ℕ):
    (c w+n)*derivC (coeff w) n=(a w+n)*(b w+n)*coeff w n:=by
  have C: c w+n≠0:=(parameter_nonzero wp n).2.2
  have N:(1+(n:ℂ))≠0:=by exact_mod_cast (show 1+n≠0 by omega)
  unfold derivC
  rw [coeff]
  unfold ratio
  field_simp [C,N]
  ring

theorem gauss_coeff {w:ℝ}(wp:0<w)(n:ℕ):
    let t:=coeff w
    let d:=derivC t
    let dd:=derivC d
    shift dd n-shift (shift dd) n+c w*d n-(a w+b w+1)*shift d n-a w*b w*t n=0:=by
  let t:=coeff w
  have E:=recurrence wp n
  change (c w+(n:ℂ))*derivC t n=(a w+n)*(b w+n)*t n at E
  change shift (derivC (derivC t)) n-shift (shift (derivC (derivC t))) n+
      c w*derivC t n-(a w+b w+1)*shift (derivC t) n-a w*b w*t n=0
  cases n with
  | zero=>simp only [shift,Nat.cast_zero,add_zero] at E ⊢;linear_combination E
  | succ k=>cases k with
    | zero=>simp only [shift,derivC,Nat.cast_zero,Nat.cast_one,Nat.reduceAdd] at E ⊢;linear_combination E
    | succ j=>simp only [shift,derivC,Nat.cast_succ] at E ⊢;linear_combination E

theorem shifted_sum {g:ℕ→ℂ}{z:ℂ}(S:Summable (fun n=>g n*z^n)):
    Summable (fun n=>shift g n*z^n) ∧ wave (shift g) z=z*wave g z:=by
  have A:Summable (fun n:ℕ=>shift g (n+1)*z^(n+1)):=by
    have E:(fun n:ℕ=>shift g (n+1)*z^(n+1))=(fun n=>z*(g n*z^n)):=by
      funext n;simp only [shift,pow_succ];ring
    rw [E]
    exact S.mul_left z
  have B:Summable (fun n:ℕ=>shift g n*z^n):=by
    apply (summable_nat_add_iff 1).mp
    exact A
  refine ⟨B,?_⟩
  unfold wave
  rw [B.tsum_eq_zero_add]
  simp only [shift,pow_zero,mul_zero,zero_mul,zero_add,pow_succ]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n;ring

def gauss(w:ℝ)(z:ℂ):ℂ:=wave (coeff w) z
def gaussD(w:ℝ)(z:ℂ):ℂ:=wave (derivC (coeff w)) z
def gaussDD(w:ℝ)(z:ℂ):ℂ:=wave (derivC (derivC (coeff w))) z

theorem actual_gauss {w:ℝ}(wp:0<w){z:ℂ}(hz:‖z‖<1):
    HasDerivAt (gauss w) (gaussD w z) z ∧ HasDerivAt (gaussD w) (gaussDD w z) z ∧
    z*(1-z)*gaussDD w z+(c w-(a w+b w+1)*z)*gaussD w z-a w*b w*gauss w z=0:=by
  let g:=coeff w
  let d:=derivC g
  let e:=derivC d
  obtain ⟨G,D,E⟩:=coeff_radii wp
  refine ⟨wave_jet G hz,wave_jet D hz,?_⟩
  have Sg:=wave_sums G hz
  have Sd:=wave_sums D hz
  have Se:=wave_sums E hz
  obtain ⟨S1,W1⟩:=shifted_sum Se
  obtain ⟨S2,W2⟩:=shifted_sum S1
  obtain ⟨S3,W3⟩:=shifted_sum Sd
  let f:=fun n=>shift e n*z^n-shift (shift e) n*z^n+c w*(d n*z^n)-
      (a w+b w+1)*(shift d n*z^n)-a w*b w*(g n*z^n)
  have T:HasSum f (wave (shift e) z-wave (shift (shift e)) z+c w*wave d z-
      (a w+b w+1)*wave (shift d) z-a w*b w*wave g z):=
    ((((S1.hasSum.sub S2.hasSum).add (Sd.hasSum.mul_left (c w))).sub
      (S3.hasSum.mul_left (a w+b w+1))).sub (Sg.hasSum.mul_left (a w*b w)))
  have zero:f=0:=by
    funext n
    change _=(0:ℂ)
    unfold f
    have j:=gauss_coeff wp n
    change shift e n-shift (shift e) n+c w*d n-(a w+b w+1)*shift d n-a w*b w*g n=0 at j
    linear_combination z^n*j
  rw [zero] at T
  have Q:=T.unique (show HasSum (0:ℕ→ℂ) 0 from hasSum_zero)
  rw [W1,W2,W1,W3] at Q
  change z*(1-z)*wave e z+(c w-(a w+b w+1)*z)*wave d z-a w*b w*wave g z=0
  linear_combination Q

theorem gauss_at_horizon(w:ℝ):gauss w 0=1:=by
  unfold gauss wave
  have E:(fun n=>coeff w n*(0:ℂ)^n)=fun n=>if n=0 then 1 else 0:=by
    funext n;cases n <;>simp [coeff]
  rw [E];simp

#print axioms actual_gauss
#print axioms gauss_at_horizon
end AdS5CFT4.Gauge.Lightcone
