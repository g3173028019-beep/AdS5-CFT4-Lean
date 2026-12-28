import AdS5CFT4.Protected.YoungUniformWindow
import AdS5CFT4.Protected.SPOBMNLogBound
/-! Sharpness is attained by actual full Young states from the
lowest/highest allowed hole raise of the original filled sea.
The two envelope products are exactly existing measured hook
packets, not invented large-rank comparison eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Finset
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS5CFT4.Protected.SPOExact
open scoped Classical

theorem lower_hook_packet(N J:ℕ):normalizedLower N J=BMN.packet N J 0:=by
 unfold normalizedLower BMN.packet
 rw [←Finset.prod_range_reflect (fun j=>1+BMN.offset N J 0 j) J]
 apply prod_congr rfl
 intro j hj
 have H:j<J:=mem_range.mp hj
 unfold BMN.offset
 rw [Nat.cast_sub (show j≤J-1 by omega),Nat.cast_sub (show 1≤J by omega)]
 push_cast
 ring

theorem upper_hook_packet(N J:ℕ)(hJ:0<J):normalizedUpper N J=BMN.packet N J (J-1):=by
 unfold normalizedUpper BMN.packet
 apply prod_congr rfl;intro j _
 unfold BMN.offset
 rw [Nat.cast_sub (show 1≤J by omega)]
 push_cast
 ring

def lowHole{N J:ℕ}(h:J≤N)(hJ:0<J):Holes N J:=
 ⟨⟨N-J,by omega⟩,by change N≤N-J+J;omega⟩
def highHole{N J:ℕ}(h:J≤N)(hJ:0<J):Holes N J:=
 ⟨⟨N-1,by omega⟩,by change N≤N-1+J;omega⟩

lemma actual_hook_weight{N J:ℕ}(a:Holes N J):
 realWeight (hookYoung a)=((a.val.val+J).factorial:ℝ)/a.val.val.factorial:=by
 have E:=hook_contentNorm a
 rw [actual_real_weight] at E
 have F:(realWeight (hookYoung a):ℂ)=((((a.val.val+J).factorial:ℝ)/a.val.val.factorial:ℝ):ℂ):=by push_cast;exact E
 exact Complex.ofReal_inj.mp F

theorem low_attainment{N J:ℕ}(h:J≤N)(hJ:0<J):
 realWeight (hookYoung (lowHole h hJ))/(N:ℝ)^J=normalizedLower N J:=by
 rw [lower_hook_packet,BMN.actual_packet h hJ,actual_hook_weight]
 simp [lowHole]

theorem high_attainment{N J:ℕ}(h:J≤N)(hJ:0<J):
 realWeight (hookYoung (highHole h hJ))/(N:ℝ)^J=normalizedUpper N J:=by
 rw [upper_hook_packet N J hJ,BMN.actual_packet h hJ,actual_hook_weight]
 unfold highHole
 have E:N-J+(J-1)=N-1:=by omega
 simp [E]

theorem real_sharp_Young_states{N J:ℕ}(h:J≤N)(hJ:0<J):
 ∃m n:Labels N J,realWeight m.val/(N:ℝ)^J=normalizedLower N J∧
     realWeight n.val/(N:ℝ)^J=normalizedUpper N J:=by
 exact ⟨hookLabel (lowHole h hJ),hookLabel (highHole h hJ),low_attainment h hJ,high_attainment h hJ⟩

#print axioms real_sharp_Young_states
end AdS5CFT4.Protected.YoungUniform
