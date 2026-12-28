import AdS5CFT4.Gauge.ROpticalCoefficients

/-! # From the true convergent horizon solution to the optical differential equation
A rigorous coefficient shift in the open disk, justified by actual
summability of the function and its two derivative series. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set
open scoped Topology

def shift (u:ℕ→ℂ):ℕ→ℂ
  | 0 => 0
  | n+1 => u n
private theorem shift_bd {u:ℕ→ℂ} (h:bd u):bd (shift u):=by
  obtain ⟨M,e⟩:=h;refine ⟨max 0 M,?_⟩;intro n;cases n with
  | zero=>simp [shift]
  | succ n=>exact (e n).trans (le_max_right ..)

theorem wave_shift {u:ℕ→ℂ} (h:bd u) {z:ℂ} (hz:‖z‖<1):wave (shift u) z=z*wave u z:=by
  have S:=wave_sum (shift_bd h) hz
  rw [wave,S.tsum_eq_zero_add];simp only [shift,pow_zero,zero_mul,zero_add,pow_succ]
  unfold wave;rw [←tsum_mul_left];apply tsum_congr;intro n;ring

theorem gauss_coeff {a b:ℂ} (hc:clear (1+a+b)) (n:ℕ):
    let t:=term a b;let d:=derivC t;let dd:=derivC d
    shift dd n-shift (shift dd) n+(1+a+b)*d n-(1+a+b)*shift d n-a*b*t n=0:=by
  let t:=term a b
  have e:= (term_step hc n).1
  change (1+a+b+(n:ℂ))*derivC t n=(a+n)*(b+n)*t n at e
  change shift (derivC (derivC t)) n-shift (shift (derivC (derivC t))) n+(1+a+b)*derivC t n-(1+a+b)*shift (derivC t) n-a*b*t n=0
  cases n with
  | zero=>simp only [shift,Nat.cast_zero,add_zero] at e ⊢;linear_combination e
  | succ k=>cases k with
    | zero=>simp only [shift,derivC,Nat.cast_zero,Nat.cast_one,Nat.reduceAdd] at e ⊢;linear_combination e
    | succ j=>simp only [shift,derivC,Nat.cast_succ] at e ⊢;linear_combination e

theorem original_gauss {a b:ℂ} (ha:clear (1+a)) (hb:clear (1+b)) (hc:clear (1+a+b)) {y:ℂ} (hy:‖y‖<1):
    let g:=term a b;let d:=derivC g;let e:=derivC d
    HasDerivAt (wave g) (wave d y) y ∧ HasDerivAt (wave d) (wave e y) y ∧
    y*(1-y)*wave e y+(1+a+b)*(1-y)*wave d y-a*b*wave g y=0:=by
  let g:=term a b;let d:=derivC g;let e:=derivC d
  obtain ⟨G,D,E⟩:=coefficients_bounded ha hb hc
  refine ⟨wave_der G hy,wave_der D hy,?_⟩
  let f:=fun n=>shift e n*y^n-shift (shift e) n*y^n+(1+a+b)*(d n*y^n)-(1+a+b)*(shift d n*y^n)-a*b*(g n*y^n)
  have u:=(wave_sum (shift_bd E) hy).hasSum
  have u2:=(wave_sum (shift_bd (shift_bd E)) hy).hasSum
  have tD:=(wave_sum D hy).hasSum.mul_left (1+a+b)
  have tS:=(wave_sum (shift_bd D) hy).hasSum.mul_left (1+a+b)
  have tG:=(wave_sum G hy).hasSum.mul_left (a*b)
  have T:HasSum f (wave (shift e) y-wave (shift (shift e)) y+(1+a+b)*wave d y-(1+a+b)*wave (shift d) y-a*b*wave g y):=
    ((((u.sub u2).add tD).sub tS).sub tG)
  have zero:f=0:=by
    funext n;change _= (0:ℂ);unfold f
    have j:=gauss_coeff hc n
    change shift e n-shift (shift e) n+(1+a+b)*d n-(1+a+b)*shift d n-a*b*g n=0 at j
    linear_combination y^n*j
  rw [zero] at T
  have z:=T.unique (show HasSum (0:ℕ→ℂ) 0 from hasSum_zero)
  rw [wave_shift (shift_bd E) hy,wave_shift E hy,wave_shift D hy] at z
  change y*(1-y)*wave e y+(1+a+b)*(1-y)*wave d y-a*b*wave g y=0
  linear_combination z
#print axioms original_gauss
end AdS5CFT4.Gauge.ROptics.Source
