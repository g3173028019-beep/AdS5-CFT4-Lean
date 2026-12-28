import AdS5CFT4.Protected.HiddenTen3333Barnes
/-! Exact finite Gamma reductions at the first twist-eight
4444 row. Each angular monomial has two possible shifted
denominator factors. Canceling them uses actual Gamma
recursions, with strictly positive real arguments, not a
formal rational treatment of the contour integral. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex Finset MeasureTheory
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open AdS5CFT4.Protected.HiddenTen.ThreeRow

def gammaCoeff(k r:Fin 3):ℂ:=if k=0 then if r=0 then 1 else 0
 else if k=1 then if r=0∨r=1 then 1 else 0
 else if r=2 then 1 else 2

lemma positive_re_ne(z:ℂ)(h:0<z.re):z≠0:=by intro E;simpa [E] using h
lemma positive_shift(z:ℂ)(h:0<z.re)(n:ℕ):z+(n:ℂ)≠0:=
 positive_re_ne _ (by simp;linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem actual_gamma_polynomial(k:Fin 3)(z:ℂ)(h:0<z.re):
 Gamma (z+(k.val:ℂ)+1)=z*(∑r:Fin 3,gammaCoeff k r*Gamma (z+(r.val:ℂ))):=by
 fin_cases k <;>norm_num [gammaCoeff,Fin.sum_univ_three]
 · rw [Gamma_add_one z (positive_re_ne z h)] <;>ring
 · rw [Gamma_add_one (z+1) (positive_shift z h 1),Gamma_add_one z (positive_re_ne z h)]
   ring
 · have A:Gamma (z+2+1)=(z+2)*Gamma (z+2):=Gamma_add_one _ (positive_shift z h 2)
   have H:z+1≠0:=by simpa using positive_shift z h 1
   have B:Gamma (z+2)=(z+1)*Gamma (z+1):=by rw [show z+2=(z+1)+1 by ring,Gamma_add_one _ H]
   rw [A,B,Gamma_add_one z (positive_re_ne z h)]
   ring

theorem actual_pair_polynomial(k j:Fin 3)(a b:ℝ)(ha:0<a)(hb:0<b)(y:ℝ):
 pair (a+k.val+1) (b+j.val+1) y=
 ((a:ℂ)+freq y)*((b:ℂ)-freq y)*
 (∑r:Fin 3,∑s:Fin 3,gammaCoeff k r*gammaCoeff j s*pair (a+r.val) (b+s.val) y):=by
 have A:0<((a:ℂ)+freq y).re:=by simpa [freq] using ha
 have B:0<((b:ℂ)-freq y).re:=by simpa [freq] using hb
 have E:=actual_gamma_polynomial k ((a:ℂ)+freq y) A
 have F:=actual_gamma_polynomial j ((b:ℂ)-freq y) B
 unfold pair
 push_cast
 rw [show (a:ℂ)+k.val+1+freq y=(a+freq y)+k.val+1 by ring,E,
   show (b:ℂ)+j.val+1-freq y=(b-freq y)+j.val+1 by ring,F]
 calc
   _=(((a:ℂ)+freq y)*((b:ℂ)-freq y))*
     ((∑r:Fin 3,gammaCoeff k r*Gamma ((a:ℂ)+freq y+r.val))*
      (∑s:Fin 3,gammaCoeff j s*Gamma ((b:ℂ)-freq y+s.val))):=by ring
   _=_:=by
     congr 1
     rw [sum_mul]
     simp_rw [mul_sum]
     apply sum_congr rfl;intro r _
     apply sum_congr rfl;intro s _
     rw [show (a:ℂ)+freq y+r.val=(a:ℂ)+r.val+freq y by ring,
         show (b:ℂ)-freq y+s.val=(b:ℂ)+s.val-freq y by ring]
     ring

#print axioms actual_gamma_polynomial
#print axioms actual_pair_polynomial
end AdS5CFT4.Protected.HiddenTen.FourRow
