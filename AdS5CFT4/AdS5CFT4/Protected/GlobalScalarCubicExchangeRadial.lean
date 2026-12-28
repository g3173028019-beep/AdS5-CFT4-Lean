import AdS5CFT4.Protected.GlobalQuarticEnergy
/-! Selected second-order global cubic s-channel: two identical
standard scalar ground modes of Δ≥3 can source a distinct scalar
of Q=2Δ−2. Its actual Jacobi receiving polynomial test is the
constant 1, so all n>0 (in particular the n=1 exactly degenerate
mode) have a strictly vanishing original radial overlap. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real Polynomial MeasureTheory AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalKKResonance
open AdS5CFT4.Gauge.GlobalBreathing (inner annihilate_polynomial)
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open scoped Polynomial Interval

def receiving(Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):Label:=⟨2*Δ-2,0,n,by linarith⟩
def incoming(Δ:ℝ)(hΔ:3≤Δ):Label:=ground Δ (by linarith)

lemma genuine_allowed(Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):
 allowed (incoming Δ hΔ) (incoming Δ hΔ) (receiving Δ hΔ n) 0 0:=by
 unfold allowed incoming receiving ground
 constructor
 · norm_num
 · push_cast;ring

lemma ground_test(Δ:ℝ)(hΔ:3≤Δ):
 test (incoming Δ hΔ) (incoming Δ hΔ) 0 0=1:=by
 unfold test incoming ground
 simp [poly_ground (by linarith : 2≤Δ)]

def bareOverlap(L Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):ℝ:=
 cubicOverlap L (incoming Δ hΔ) (incoming Δ hΔ) (receiving Δ hΔ n)

theorem overlap_read(L Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):
 bareOverlap L Δ hΔ n=L^5/2*inner (2*Δ-2) 0 n 1:=by
 unfold bareOverlap
 rw [actual_overlap _ _ _ 0 0 (genuine_allowed Δ hΔ n),ground_test]
 rfl

theorem all_excited_zero(L Δ:ℝ)(hΔ:3≤Δ)(n:ℕ)(hn:0<n):
 bareOverlap L Δ hΔ n=0:=by
 rw [overlap_read,annihilate_polynomial (by linarith:2≤2*Δ-2) 0 n 1 (by simpa using hn),mul_zero]

lemma ground_inner(Δ:ℝ)(hΔ:3≤Δ):
 inner (2*Δ-2) 0 0 1=1/((2*Δ-3)*(2*Δ-2)):=by
 unfold AdS5CFT4.Gauge.GlobalBreathing.inner
 simp only [poly_ground (by linarith:2≤2*Δ-2),eval_one,mul_one,radialWeight,Nat.cast_zero,zero_add,rpow_one]
 have H:=AdS5CFT4.Protected.GlobalQuartic.ground_beta (Δ:=(2*Δ-1)/2) (by linarith)
 rw [show 2*((2*Δ-1)/2)-3=2*Δ-2-2 by ring,
     show 2*((2*Δ-1)/2)-2=2*Δ-3 by ring,
     show 2*((2*Δ-1)/2)-1=2*Δ-2 by ring] at H
 exact H

theorem actual_ground_overlap(L Δ:ℝ)(hΔ:3≤Δ):
 bareOverlap L Δ hΔ 0=L^5/(2*(2*Δ-3)*(2*Δ-2)):=by
 rw [overlap_read L Δ hΔ 0,ground_inner Δ hΔ]
 field_simp [show 2*Δ-3≠0 by linarith,show 2*Δ-2≠0 by linarith]
 <;>ring

theorem resonant_energy(Δ:ℝ)(hΔ:3≤Δ):
 frequency (receiving Δ hΔ 1)=2*frequency (incoming Δ hΔ) ∧
 bareOverlap 1 Δ hΔ 1=0:=by
 constructor
 · simp [frequency,omega,receiving,incoming,ground]
 · exact all_excited_zero 1 Δ hΔ 1 (by decide)

#print axioms all_excited_zero
#print axioms actual_ground_overlap
#print axioms resonant_energy
end AdS5CFT4.Protected.GlobalCubicExchange
