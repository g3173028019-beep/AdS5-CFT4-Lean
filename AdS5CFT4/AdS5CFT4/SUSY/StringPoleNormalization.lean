import AdS5CFT4.SUSY.TwistSixStringDiscontinuity
import AdS5CFT4.SUSY.MixedDigammaPoles

/-! # Absolute residues of the first two R⁴ loop poles from independent trees
In unit two-point normalization at c⁻², compare the original 2222 and
2233 cut to the independent position-space reconstruction of Drummond and
Paul, arXiv:1912.07632 Eq. (3.14), not just a ratio of residues. The
latter uses external raw 2·2 and a=1/(4c). Its ordered 0|3 and 3|0
terms both occur, whereas its identical 3|3 term occurs once. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open Hahn OneLoopLC PositiveBlock

/-- Reduced source polynomials f_(0|3) and f_(3|3); ζ factors stripped. -/
def pubT (s:ℂ):= -16*(63*s^4-644*s^3+2772*s^2-5776*s+4800)
def pubB (s:ℂ):= -(1080/7)*(462*s^7-11627*s^6+134274*s^5-908180*s^4+3841208*s^3-10071488*s^2+15053056*s-9838080)
def polar (f:ℂ→ℂ)(orders:ℂ)(s:ℂ):=orders/64*f s*(Complex.digamma (2-s/2)+Real.eulerMascheroniConstant)
def lowPole (R:ℂ)(V:ℝ):=R/4*coeffLog M0 V
def nextPole (R:ℂ)(V:ℝ):= -(R/4)*sing V

theorem residue {f:ℂ→ℂ}(orders:ℂ)(n:ℕ)(c:ContinuousAt f (4+2*n)):
    Tendsto (fun h:ℂ↦2*h*polar f orders (4+2*n+2*h)) hole (𝓝 (orders/32*f (4+2*n))):=by
  have I:Tendsto (fun h:ℂ↦h) hole (𝓝 0):=nhdsWithin_le_nhds
  have F:Tendsto (fun h:ℂ↦4+2*(n:ℂ)+2*h) hole (𝓝 (4+2*n)):=by simpa using (I.const_mul 2).const_add (4+2*(n:ℂ))
  have G:=(psi_pole n).add (I.mul_const (Real.eulerMascheroniConstant:ℂ))
  rw [zero_mul,add_zero] at G
  have K:=((c.tendsto.comp F).mul G).const_mul (orders/32);rw [mul_one] at K
  apply K.congr';filter_upwards with h;unfold polar
  rw [show 2-(4+2*(n:ℂ)+2*h)/2= -(n:ℂ)-h by ring];simp only [Function.comp_def];ring

theorem source_poles:
    Tendsto (fun h:ℂ↦2*h*polar pubT 2 (4+2*h)) hole (𝓝 (-960)) ∧
    Tendsto (fun h:ℂ↦2*h*polar pubT 2 (6+2*h)) hole (𝓝 (-12480)) ∧
    Tendsto (fun h:ℂ↦2*h*polar pubB 1 (4+2*h)) hole (𝓝 (-518400/7)) ∧
    Tendsto (fun h:ℂ↦2*h*polar pubB 1 (6+2*h)) hole (𝓝 (-53395200/7)):=by
  have T:=fun n:ℕ↦residue (f:=pubT) 2 n (by unfold pubT;fun_prop)
  have B:=fun n:ℕ↦residue (f:=pubB) 1 n (by unfold pubB;fun_prop)
  exact ⟨by convert T 0 using 1 <;>norm_num [pubT],by convert T 1 using 1 <;>norm_num [pubT],
    by convert B 0 using 1 <;>norm_num [pubB],by convert B 1 using 1 <;>norm_num [pubB]⟩

/-- Independent true Mellin contours multiply the simple poles by
−1/4: oriented right closure, first 1/2 from s−s₀=2h, second from
exp(h log U)'s quadratic Taylor coefficient. Both squared Γ residues
are +1 at n=0,1. -/
theorem readout {V:ℝ}(v:0<V)(h:V≤1):
    lowPole (-960) V=((432/7)*series 4 (1-V):ℝ) ∧
    nextPole (-12480) V=((139776/49)*series 5 (1-V):ℝ) ∧
    lowPole (-518400/7) V=((233280/49)*series 4 (1-V):ℝ) ∧
    nextPole (-53395200/7) V=((598026240/343)*series 5 (1-V):ℝ):=by
  unfold lowPole nextPole;rw [splitR v h,actual v h];unfold block0;push_cast;refine ⟨?_,?_,?_,?_⟩ <;>ring

#print axioms source_poles
#print axioms readout
end AdS5CFT4.SUSY.MixedString
