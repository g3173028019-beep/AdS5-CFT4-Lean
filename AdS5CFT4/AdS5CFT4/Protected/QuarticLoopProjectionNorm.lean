import AdS5CFT4.Protected.QuarticLoopProjectedExchange
/-! Genuine selected weight-four m=2 insertion in the adjoint pair
channel. Relative to the original measured external norm, the raw
and monic SPO vertices give different finite-rank nonprotected
color data. This is only the projected contribution, not a claim
to all irreducible pair channels or the complete four-point
one-loop amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open AdS5CFT4.Protected.OneBridge (tTrace su_norm4 spo4 actual_spo_norm rank_sum_ne)

def rawSelectedCoefficient(N:ℕ):ℂ:= -(24:ℂ)^4/4*adjLoop N (rawPairQ N)/
 (Gaussian.inner (tTrace N 4) (tTrace N 4))^2
def spoSelectedCoefficient(N:ℕ):ℂ:= -(24:ℂ)^4/4*adjLoop N (spoPairQ N)/
 (Gaussian.inner (spo4 N) (spo4 N))^2

def rawRatio(x:ℝ):ℝ:=(x-6)^2/(x^2-6*x+18)
def spoRatio(x:ℝ):ℝ:=x*(x-9)/((x-4)*(x+1))

lemma rank4_factors{N:ℕ}(hN:4≤N):
 (N:ℂ)^4-6*(N:ℂ)^2+18≠0∧(N:ℂ)^2-9≠0:=by
 have H:(4:ℝ)≤N:=by exact_mod_cast hN
 have E:0<(N:ℝ)^4-6*(N:ℝ)^2+18:=by nlinarith [sq_nonneg ((N:ℝ)^2-3)]
 have F:0<(N:ℝ)^2-9:=by nlinarith
 exact ⟨by exact_mod_cast E.ne',by exact_mod_cast F.ne'⟩

theorem normalized_raw_selected{N:ℕ}(hN:4≤N):
 rawSelectedCoefficient N= ((-32*(N:ℝ)/((N:ℝ)^2-1)*(rawRatio ((N:ℝ)^2))^2:ℝ):ℂ):=by
 have H:0<N:=by omega
 obtain ⟨A,B,C⟩:=rank_factors (show 3≤N by omega)
 obtain ⟨D,E⟩:=rank4_factors hN
 rw [rawSelectedCoefficient,raw_selected_loop (show 3≤N by omega),su_norm4 H,rawBridge,rawRatio]
 push_cast
 field_simp [A,B,C,D,E]
 ring

theorem normalized_spo_selected{N:ℕ}(hN:4≤N):
 spoSelectedCoefficient N= ((-32*(N:ℝ)/((N:ℝ)^2-1)*(spoRatio ((N:ℝ)^2))^2:ℝ):ℂ):=by
 have H:0<N:=by omega
 obtain ⟨A,B,C⟩:=rank_factors (show 3≤N by omega)
 obtain ⟨D,E⟩:=rank4_factors hN
 rw [spoSelectedCoefficient,spo_selected_loop (show 3≤N by omega),actual_spo_norm H,monicBridge,spoRatio]
 push_cast
 field_simp [A,B,C,D,E,rank_sum_ne N]
 ring

lemma ratio_diff{ x:ℝ}(h:16≤x):
 rawRatio x-spoRatio x= -2*(x-24)*(2*x-3)/((x^2-6*x+18)*(x-4)*(x+1)):=by
 have A:0<x^2-6*x+18:=by nlinarith [sq_nonneg (x-3)]
 have B:0<x-4:=by linarith
 have C:0<x+1:=by linarith
 unfold rawRatio spoRatio
 apply (eq_div_iff (mul_ne_zero (mul_ne_zero A.ne' B.ne') C.ne')).mpr
 rw [sub_mul]
 have E:((x-6)^2/(x^2-6*x+18))*((x^2-6*x+18)*(x-4)*(x+1))=
   (x-6)^2*(x-4)*(x+1):=by
     rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ A.ne']
 have F:(x*(x-9)/((x-4)*(x+1)))*((x^2-6*x+18)*(x-4)*(x+1))=
   x*(x-9)*(x^2-6*x+18):=by
     rw [show (x^2-6*x+18)*(x-4)*(x+1)=((x-4)*(x+1))*(x^2-6*x+18) by ring,
       ←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero B.ne' C.ne')]
 rw [E,F]
 ring

lemma ratio_positive{x:ℝ}(h:16≤x):0<rawRatio x∧0<spoRatio x:=by
 constructor
 · unfold rawRatio
   exact div_pos (sq_pos_of_pos (by linarith)) (by nlinarith [sq_nonneg (x-3)])
 · unfold spoRatio
   exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- A concrete sign reversal of the normalized projected color
difference: rank four is exceptional relative to all higher
physical ranks. No cancellation with other irreps is inferred. -/
theorem projected_difference_at_four:(rawSelectedCoefficient 4).re<(spoSelectedCoefficient 4).re:=by
 rw [normalized_raw_selected (by norm_num),normalized_spo_selected (by norm_num),Complex.ofReal_re,Complex.ofReal_re]
 norm_num [rawRatio,spoRatio]

theorem projected_difference_from_five{N:ℕ}(hN:5≤N):
 (spoSelectedCoefficient N).re<(rawSelectedCoefficient N).re:=by
 have H:4≤N:=by omega
 rw [normalized_raw_selected H,normalized_spo_selected H,Complex.ofReal_re,Complex.ofReal_re]
 have P:(5:ℝ)≤N:=by exact_mod_cast hN
 let x:ℝ:=(N:ℝ)^2
 have hx:25≤x:=by dsimp [x];nlinarith
 have D:=ratio_diff (show 16≤x by linarith)
 have Q:(rawRatio x-spoRatio x)<0:=by
   rw [D]
   have A:0<x-24:=by linarith
   have B:0<2*x-3:=by linarith
   exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) A) B)
     (mul_pos (mul_pos (by nlinarith [sq_nonneg (x-3)]) (by linarith)) (by linarith))
 have HP:=ratio_positive (show 16≤x by linarith)
 have M:rawRatio x^2<spoRatio x^2:=by nlinarith [mul_pos (show 0<spoRatio x-rawRatio x by linarith) (add_pos HP.1 HP.2)]
 change (-32*(N:ℝ)/((N:ℝ)^2-1))*spoRatio x^2 < (-32*(N:ℝ)/((N:ℝ)^2-1))*rawRatio x^2
 exact mul_lt_mul_of_neg_left M (div_neg_of_neg_of_pos (by linarith) (by nlinarith))

#print axioms normalized_raw_selected
#print axioms normalized_spo_selected
#print axioms projected_difference_at_four
#print axioms projected_difference_from_five
end AdS5CFT4.Protected.CubicColor
