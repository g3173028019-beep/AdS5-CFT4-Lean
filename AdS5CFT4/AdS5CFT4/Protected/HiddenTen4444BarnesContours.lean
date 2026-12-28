import AdS5CFT4.Protected.HiddenTen4444Density
import AdS5CFT4.Protected.HiddenTen4444GammaReduction
/-! Actual Mellin contour strip at s=8. The two extreme
angular monomials do not share a strict separating Re t;
we integrate each on its own line (1,2,3 as appropriate),
on which every reduced Barnes Gamma argument is positive.
Combining the termwise logarithmic contributions is the
separately stated physical contour prescription. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.FourRow
open Complex Finset
open AdS5CFT4.Protected.HiddenTen
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open AdS5CFT4.Protected.HiddenTen.ThreeRow

def t0(t:Triple):ℝ:=if t.2.1=2 then 1 else if t.2.2=2 then 3 else 2
def ap(t:Triple):ℝ:=2+t0 t/2
def bp(t:Triple):ℝ:=4-t0 t/2
def al(t:Triple):ℝ:=ap t-t.2.2.val-1
def bl(t:Triple):ℝ:=bp t-t.2.1.val-1
def denom(t:Triple):ℂ:=8*(t.1.val+1)
def line44(t:Triple)(y:ℝ):ℂ:=(t0 t:ℂ)+2*freq y

theorem true_contours(t:Triple)(h:t∈compositions):
 0<ap t∧0<bp t∧0<al t∧0<bl t:=by
 simp [compositions] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>norm_num [ap,bp,al,bl,t0]

theorem no_common_positive_line:
 ¬∃x:ℝ,∀t∈compositions,0<2+x/2-t.2.2.val-1∧0<4-x/2-t.2.1.val-1:=by
 rintro ⟨x,h⟩
 have A:0<4-x/2-(2:ℕ)-1:=(h (0,2,0) (by simp [compositions])).2
 have B:0<2+x/2-(2:ℕ)-1:=(h (0,0,2) (by simp [compositions])).1
 norm_num at A B
 linarith

def base44(t:Triple)(y:ℝ):ℂ:=(pair (ap t) (bp t) y)^2
def amp44(t:Triple)(y:ℝ):ℂ:=
 1/((8-6+2*t.1.val)*(line44 t y-6+2*t.2.1.val)*
   (rzU44 8 (line44 t y)-6+2*t.2.2.val))

lemma physical_t_gamma(t:Triple)(y:ℝ):
 Gamma (4-line44 t y/2)^2*Gamma ((8+line44 t y-4)/2)^2=base44 t y:=by
 unfold base44 pair ap bp line44
 push_cast
 rw [show 4-((t0 t:ℂ)+2*freq y)/2=4-(t0 t:ℂ)/2-freq y by ring,
   show (8+((t0 t:ℂ)+2*freq y)-4)/2=2+(t0 t:ℂ)/2+freq y by ring]
 ring

lemma amp44_read(t:Triple)(y:ℝ):
 amp44 t y=1/(denom t*((al t:ℂ)+freq y)*((bl t:ℂ)-freq y)):=by
 unfold amp44 denom al bl ap bp line44 rzU44
 push_cast
 congr 1;ring
lemma denom_ne(t:Triple):denom t≠0:=by
 unfold denom
 have R:0<((t.1.val:ℝ)+1):=by positivity
 exact mul_ne_zero (by norm_num) (by exact_mod_cast R.ne')

theorem actual_gamma_cancel(t:Triple)(h:t∈compositions)(y:ℝ):
 base44 t y*amp44 t y=
 (∑r:Fin 3,∑s:Fin 3,gammaCoeff t.2.2 r*gammaCoeff t.2.1 s*
    (pair (ap t) (bp t) y*pair (al t+r.val) (bl t+s.val) y))/denom t:=by
 obtain ⟨A,B,C,D⟩:=true_contours t h
 have E:=actual_pair_polynomial t.2.2 t.2.1 (al t) (bl t) C D y
 rw [show al t+t.2.2.val+1=ap t by unfold al;ring,
     show bl t+t.2.1.val+1=bp t by unfold bl;ring] at E
 rw [base44,amp44_read,pow_two]
 nth_rw 2 [E]
 have G:=cancel_pair (pair (ap t) (bp t) y)
   (∑r:Fin 3,∑s:Fin 3,gammaCoeff t.2.2 r*gammaCoeff t.2.1 s*pair (al t+r.val) (bl t+s.val) y)
   ((al t:ℂ)+freq y) ((bl t:ℂ)-freq y) (denom t)
   (plus_ne _ C y) (minus_ne _ D y) (denom_ne t)
 rw [G]
 congr 1
 simp_rw [mul_sum]
 apply sum_congr rfl;intro r _
 apply sum_congr rfl;intro s _;ring

#print axioms true_contours
#print axioms no_common_positive_line
#print axioms actual_gamma_cancel
end AdS5CFT4.Protected.HiddenTen.FourRow
