import AdS5CFT4.Protected.HiddenTenUnequalEulerSeries
/-! True convergent 3333 singlet first-shell V dependence, with
all three physical rational terms and the absolute external
normalization. We retain the lower-twist descendants, not merely
the already known V=1 integral. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeRow
open Complex MeasureTheory
open AdS5CFT4.SUSY.BetaContour AdS5CFT4.SUSY.Hahn
open AdS4CFT3.MellinContactDoubleFourier
open AdS5CFT4.SUSY.StrongIntegrated

def fullFirst(V:ℝ):ℂ:=
 -18*Complex.exp (((-5/2:ℝ)*Real.log V:ℝ):ℂ)*
   ∫y,phase y (Real.log V)*(base y*singlet 6 (line y))

lemma first_density(y:ℝ):base y*singlet 6 (line y)=5*core y/48+(lowerB y+lowerC y)/48:=by
 unfold singlet
 rw [mul_add,←mul_div_assoc,mul_add,measured_A,measured_B,measured_C]
 ring

theorem physical_first_glue{V:ℝ}(v:0<V):
 fullFirst V=(-18:ℂ)*((5*(∫x,unequalEuler 4 4 5 V x)+
    ((∫x,unequalEuler 4 3 5 V x)+(∫x,unequalEuler 3 4 5 V x))/2:ℝ):ℂ):=by
 unfold fullFirst
 simp_rw [first_density]
 have A:=pair_product_int (a:=5/2) (b:=5/2) (c:=3/2) (d:=3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.log V)
 have B:=pair_product_int (a:=5/2) (b:=5/2) (c:=3/2) (d:=1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.log V)
 have C:=pair_product_int (a:=5/2) (b:=5/2) (c:=1/2) (d:=3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.log V)
 have E(y:ℝ):phase y (Real.log V)*(5*core y/48+(lowerB y+lowerC y)/48)=
   (5/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (3/2) y)+
   (1/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (1/2) y)+
   (1/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (1/2) (3/2) y):=by
   unfold core lowerB lowerC;ring
 -- Keep all three measured integrands distinct.
 have F:(∫y,phase y (Real.log V)*(5*core y/48+(lowerB y+lowerC y)/48))=
    5/48*mixed4 (5/2) (5/2) (3/2) (3/2) (Real.log V)+
    1/48*mixed4 (5/2) (5/2) (3/2) (1/2) (Real.log V)+
    1/48*mixed4 (5/2) (5/2) (1/2) (3/2) (Real.log V):=by
   simp_rw [E]
   have AA:Integrable (fun y=>(5/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (3/2) y)):=A.const_mul _
   have BB:Integrable (fun y=>(1/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (1/2) y)):=B.const_mul _
   have CC:Integrable (fun y=>(1/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (1/2) (3/2) y)):=C.const_mul _
   have AB:Integrable (fun y=>(5/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (3/2) y)+
     (1/48:ℂ)*(phase y (Real.log V)*pair (5/2) (5/2) y*pair (3/2) (1/2) y)):=AA.add BB
   rw [integral_add AB CC,integral_add AA BB,integral_const_mul,integral_const_mul,integral_const_mul]
   rfl
 rw [F]
 have H:=unequal_glued (5/2) (5/2) (3/2) (3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  4 4 5 (by norm_num) (by norm_num) (by norm_num) v
 have J:=unequal_glued (5/2) (5/2) (3/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  4 3 5 (by norm_num) (by norm_num) (by norm_num) v
 have K:=unequal_glued (5/2) (5/2) (1/2) (3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  3 4 5 (by norm_num) (by norm_num) (by norm_num) v
 have g5:Real.Gamma 5=24:=by simpa [Nat.factorial] using gf 4
 have g3:Real.Gamma 3=2:=by simpa [Nat.factorial] using gf 2
 norm_num [g5,g3] at H J K
 push_cast at H J K ⊢
 simp_rw [show -(5/2*(Real.log V:ℂ))=(-5/2)*(Real.log V:ℂ) by ring] at H J K
 linear_combination (-18*5/48:ℂ)*H+(-18/48:ℂ)*J+(-18/48:ℂ)*K

def firstCoef(m:ℕ):ℝ:= -18*(5*unequalCoef 4 4 m+(unequalCoef 4 3 m+unequalCoef 3 4 m)/2)

theorem actual_first_series{z:ℝ}(Z:0≤z)(D:z<1):
 HasSum (fun m=>z^m*firstCoef m) (fullFirst (1-z)).re:=by
 have A:=unequal_series 4 4 (by decide) (by decide) Z D
 have B:=unequal_series 4 3 (by decide) (by decide) Z D
 have C:=unequal_series 3 4 (by decide) (by decide) Z D
 rw [physical_first_glue (by linarith:0<1-z)]
 rw [show (-18:ℂ)=((-18:ℝ):ℂ) by norm_num,←Complex.ofReal_mul,Complex.ofReal_re]
 apply (((A.mul_left 5).add ((B.add C).div_const 2)).mul_left (-18)).congr_fun
 intro m;unfold firstCoef;ring

theorem first_three_coefficients:
 firstCoef 0= -33/35 ∧ firstCoef 1= -33/14 ∧ firstCoef 2= -111/28:=by
 unfold firstCoef unequalCoef bin mass
 have g3:Real.Gamma 3=2:=by simpa [Nat.factorial] using gf 2
 have g4:Real.Gamma 4=6:=by simpa [Nat.factorial] using gf 3
 have g5:Real.Gamma 5=24:=by simpa [Nat.factorial] using gf 4
 have g6:Real.Gamma 6=120:=by simpa [Nat.factorial] using gf 5
 have g7:Real.Gamma 7=720:=by simpa [Nat.factorial] using gf 6
 have g8:Real.Gamma 8=5040:=by simpa [Nat.factorial] using gf 7
 have g9:Real.Gamma 9=40320:=by simpa [Nat.factorial] using gf 8
 have g10:Real.Gamma 10=362880:=by simpa [Nat.factorial] using gf 9
 norm_num [g3,g4,g5,g6,g7,g8,g9,g10,Nat.choose]

#print axioms physical_first_glue
#print axioms actual_first_series
#print axioms first_three_coefficients
end AdS5CFT4.Protected.HiddenTen.ThreeRow
