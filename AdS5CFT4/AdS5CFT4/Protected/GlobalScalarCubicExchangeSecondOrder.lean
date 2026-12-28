import AdS5CFT4.Protected.GlobalScalarCubicExchangeNorm
import AdS5CFT4.Protected.GlobalScalarCubicExchangeFock
/-! Actual selected second-order energy contribution mediated by
one receiving scalar in its full s-wave radial tower. The resonant
n=1 state lies in the degenerate complement's excluded sector, and
its original cubic matrix element independently vanishes. The usual
reduced-resolvent perturbation formula for the specified canonical
normal-ordered interaction g A² B/2 is the physical input, not a
proof of all species' multibody exchanges or a complete SYM gamma. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalKKResonance

def transition(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ)(n:ℕ):ℝ:=
 g/2*read2 0 1 (normalAAB (stateBasis 2 0))*normOverlap L Δ hΔ n

def gap(Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):ℝ:=
 2*frequency (incoming Δ hΔ)-frequency (receiving Δ hΔ n)

lemma gap_read(Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):gap Δ hΔ n=2-2*n:=by
 unfold gap frequency omega incoming receiving ground
 push_cast
 ring

theorem resonance_iff(Δ:ℝ)(hΔ:3≤Δ)(n:ℕ):gap Δ hΔ n=0↔n=1:=by
 rw [gap_read]
 constructor
 · intro H
   have E:(n:ℝ)=1:=by linarith
   exact_mod_cast E
 · rintro rfl;norm_num

theorem actual_resonant_matrix_zero(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ):
 gap Δ hΔ 1=0∧transition L Δ hΔ g 1=0:=by
 exact ⟨(resonance_iff Δ hΔ 1).mpr rfl,by rw [transition,normalized_excited_zero _ _ _ _ (by decide),mul_zero]⟩

def complementTerm(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ)(n:ℕ):ℝ:=
 if gap Δ hΔ n=0 then 0 else transition L Δ hΔ g n^2/gap Δ hΔ n

theorem excited_terms_zero(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ)(n:ℕ)(hn:0<n):
 complementTerm L Δ hΔ g n=0:=by
 unfold complementTerm transition
 rw [normalized_excited_zero _ _ _ _ hn,mul_zero,zero_pow (by decide: (2:ℕ)≠0),zero_div,ite_self]

def selectedSecondOrder(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ):ℝ:=∑'n:ℕ,complementTerm L Δ hΔ g n

theorem actual_selected_second_order{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(g:ℝ):
 selectedSecondOrder L Δ hΔ g=g^2*L/(128*π^2*(2*Δ-3)):=by
 unfold selectedSecondOrder
 rw [tsum_eq_single 0]
 · unfold complementTerm
   rw [gap_read,show (2-2*(0:ℕ):ℝ)=2 by norm_num,if_neg (by norm_num)]
   unfold transition
   rw [true_cubic_transition,mul_pow,mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ)),normOverlap_sq_ground hL hΔ]
   field_simp [pi_ne_zero,show 2*Δ-3≠0 by linarith] <;>ring
 · intro n hn
   exact excited_terms_zero L Δ hΔ g n (Nat.pos_of_ne_zero hn)

theorem selected_334_ground_exchange{L:ℝ}(hL:0<L)(g:ℝ):
 selectedSecondOrder L 3 (by norm_num) g=g^2*L/(384*π^2):=by
 rw [actual_selected_second_order hL]
 norm_num
 ring

#print axioms actual_resonant_matrix_zero
#print axioms actual_selected_second_order
#print axioms selected_334_ground_exchange
end AdS5CFT4.Protected.GlobalCubicExchange
