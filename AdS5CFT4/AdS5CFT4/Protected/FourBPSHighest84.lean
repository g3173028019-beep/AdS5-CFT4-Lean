import AdS5CFT4.Protected.FourBPSPrimaryQuotientR
/-! The actual four-Q Lorentz scalar has a genuinely nonzero
conformal-primary quotient class, and each positive SU(4)
root annihilates that class. Combined with the actual Cartan
(2,0,0,-2) this is the Dynkin highest weight [2,0,2] (84).
The full P-orthogonal representative and its norm, distinct
from the raw measured four-Q norm 144, are not assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.FourBPS
open AdS5CFT4.SUSY.Singleton
open AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset

lemma R_left_on(a b c:Fin 4)(i:Fin 2)(h:a≠b)(v:WordFock 4):
 WR a b (LQ i c v)=LQ i c (WR a b v)+(if c=a then -LQ i b v else 0):=by
 have E:=LinearMap.congr_fun (word_R_left a b c i h) v
 change WR a b (LQ i c v)-LQ i c (WR a b v)=_ at E
 have H:(-(if c=a then LQ i b else 0):WOp 4) v=(if c=a then -LQ i b v else 0):=by
   split_ifs <;>simp [LinearMap.neg_apply]
 rw [H] at E
 exact sub_eq_iff_eq_add'.mp E

lemma R_bar_on(a b c:Fin 4)(i:Fin 2)(h:a≠b)(v:WordFock 4):
 WR a b (BQ i c v)=BQ i c (WR a b v)+(if b=c then BQ i a v else 0):=by
 have E:=LinearMap.congr_fun (word_R_bar a b c i h) v
 change WR a b (BQ i c v)-BQ i c (WR a b v)=_ at E
 have H:(if b=c then BQ i a else 0:WOp 4) v=(if b=c then BQ i a v else 0):=by
   split_ifs <;>rfl
 rw [H] at E
 exact sub_eq_iff_eq_add'.mp E

theorem actual_highest_mod_translation(a b:Fin 4)(h:a<b):WR a b d4∈translations:=by
 have H:=highest_R_seed a b h
 change WR a b (BQ 1 2 (BQ 0 2 (LQ 1 1 (LQ 0 1 fourPrimary))))∈translations
 simp only [R_bar_on a b _ _ h.ne,R_left_on a b _ _ h.ne,H,map_add,map_zero,zero_add]
 fin_cases a <;>fin_cases b <;>norm_num at h
 all_goals
   simp [left_seed_inactive,left_inactive_moved,zOcc]
 all_goals first
   | exact translations.zero_mem
   | (apply translations.add_mem
      · exact bar_preserve _ _ _ (inactive_bar_two _ _ (by decide))
      · exact inactive_bar_outer _ _ _ (by decide))
   | (apply translations.add_mem
      · exact inactive_bar_outer _ _ _ (by decide)
      · exact bar_preserve _ _ _ (inactive_bar_two _ _ (by decide)))

theorem actual_nonzero_84_class:
 d4∉translations∧totalDiag 4 none d4=(6:ℂ) • d4∧
 (∀a:Fin 4,totalDiag 4 (some a) d4=(if a=0 then (2:ℂ) else if a=3 then -2 else 0) • d4)∧
 (∀ch:Bool,Wspin ch 0 1 d4=0∧Wspin ch 1 0 d4=0∧Wspin ch 0 0 d4-Wspin ch 1 1 d4=0)∧
 (∀a b:Fin 4,a<b→WR a b d4∈translations):=
 ⟨actual_nonzero_primary_quotient,actual_dimension_six,actual_R_weight,actual_lorentz_scalar,actual_highest_mod_translation⟩

#print axioms actual_highest_mod_translation
#print axioms actual_nonzero_84_class
end AdS5CFT4.Protected.FourBPS
