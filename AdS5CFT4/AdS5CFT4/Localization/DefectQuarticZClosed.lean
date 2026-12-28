import AdS5CFT4.Localization.DefectQuarticZMoments
import AdS5CFT4.Localization.DefectQuarticZPartial
/-! # Four actual distinct-distance radial moment families
The finite half-line integration is an independent evaluation of
the original rational moments. Pairwise distinct positive
absolute distances exclude only finitely many horizontal
coordinates in a separated four-point configuration. Equal
distances may be filled by continuity, but are not needed for
the two-dimensional Lebesgue integral.
-/
open Real Set MeasureTheory Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticZClosed
open DefectQuarticCauchy DefectQuarticZMoments DefectQuarticZPartial
structure Distances where
  a : ℝ
  b : ℝ
  d : ℝ
  A : 0<a
  B : 0<b
  D : 0<d
  AB : a≠b
  AD : a≠d
  BD : b≠d

def Distances.vec(w:Distances):Fin 3→ℝ:=![w.a,w.b,w.d]
theorem Distances.vec_pos(w:Distances)(i:Fin 3):0<w.vec i:=by
  fin_cases i <;>first | exact w.A | exact w.B | exact w.D

theorem squares_ne{a b:ℝ}(A:0<a)(B:0<b)(N:a≠b):a^2≠b^2:=by
  intro E
  have H:(a-b)*(a+b)=0:=by linarith only [show (a-b)*(a+b)=a^2-b^2 by ring,E]
  exact N (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (by positivity)))

theorem Distances.AB2(w:Distances):w.a^2≠w.b^2:=squares_ne w.A w.B w.AB
theorem Distances.AD2(w:Distances):w.a^2≠w.d^2:=squares_ne w.A w.D w.AD
theorem Distances.BD2(w:Distances):w.b^2≠w.d^2:=squares_ne w.B w.D w.BD

def m111(a b d z:ℝ):ℝ:=z^2/((den a z)*(den b z)*(den d z))
def c111vec(a b d:ℝ):Fin 3→ℝ:=![c111 (a^2) (b^2) (d^2),c111 (b^2) (a^2) (d^2),c111 (d^2) (a^2) (b^2)]
def e111vec(a b d:ℝ):Fin 3→ℝ:=![0,0,0]
def v111(a b d:ℝ):ℝ:=1/(2*(a+b)*(a+d)*(b+d))

theorem actual111(w:Distances):m111 w.a w.b w.d=lin w.vec (c111vec w.a w.b w.d) (e111vec w.a w.b w.d):=by
  funext z
  have F:=frac111 (z^2) (w.a^2) (w.b^2) (w.d^2) w.AB2 w.AD2 w.BD2
    (by positivity [w.A]) (by positivity [w.B]) (by positivity [w.D])
  unfold m111 lin Distances.vec c111vec e111vec k1 k2 den
  simp [Fin.sum_univ_three]
  -- All factors appear in the checked partial fraction identity.
  convert F using 1 <;>ring

theorem L1_111(w:Distances):IntegrableOn (m111 w.a w.b w.d) (Ioi 0):=by
  rw [actual111];exact lin_L1 _ _ _ w.vec_pos
set_option maxHeartbeats 1500000 in
theorem algebra111(w:Distances):
    value w.vec (c111vec w.a w.b w.d) (e111vec w.a w.b w.d)=v111 w.a w.b w.d:=by
  rcases w with ⟨a,b,d,A,B,D,AB,AD,BD⟩
  unfold value Distances.vec c111vec e111vec v111
  simp [Fin.sum_univ_three]
  unfold DefectQuarticZPartial.c111 sep
  -- Factor differences of squares before clearing denominators.
  simp only [show b^2-a^2=(b-a)*(b+a) by ring,show d^2-a^2=(d-a)*(d+a) by ring,
    show d^2-b^2=(d-b)*(d+b) by ring,show a^2-b^2=-(b-a)*(b+a) by ring,
    show a^2-d^2=-(d-a)*(d+a) by ring,show b^2-d^2=-(d-b)*(d+b) by ring]
  field_simp [A.ne',B.ne',D.ne',sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AD.symm,
    sub_ne_zero.mpr BD.symm,show a+b≠0 by positivity,show a+d≠0 by positivity,
    show b+d≠0 by positivity,show b+a≠0 by positivity,show d+a≠0 by positivity,
    show d+b≠0 by positivity] <;>ring
theorem integral111(w:Distances):(∫z in Ioi (0:ℝ),m111 w.a w.b w.d z)=π*v111 w.a w.b w.d:=by
  rw [actual111,lin_integral _ _ _ w.vec_pos,algebra111]
#print axioms integral111

def m211(a b d z:ℝ):ℝ:=z^4/((den a z)^2*(den b z)*(den d z))
def c211vec(a b d:ℝ):Fin 3→ℝ:=![c211 (a^2) (b^2) (d^2),s211 (b^2) (a^2) (d^2),s211 (d^2) (a^2) (b^2)]
def e211vec(a b d:ℝ):Fin 3→ℝ:=![e211 (a^2) (b^2) (d^2),0,0]
def v211(a b d:ℝ):ℝ:=(a*b+a*d+2*b*d)/(4*(a+b)^2*(a+d)^2*(b+d))

theorem actual211(w:Distances):m211 w.a w.b w.d=lin w.vec (c211vec w.a w.b w.d) (e211vec w.a w.b w.d):=by
  funext z
  have F:=frac211 (z^2) (w.a^2) (w.b^2) (w.d^2) w.AB2 w.AD2 w.BD2
    (by positivity [w.A]) (by positivity [w.B]) (by positivity [w.D])
  unfold m211 lin Distances.vec c211vec e211vec k1 k2 den
  simp [Fin.sum_univ_three]
  -- All factors appear in the checked partial fraction identity.
  convert F using 1 <;>ring

theorem L1_211(w:Distances):IntegrableOn (m211 w.a w.b w.d) (Ioi 0):=by
  rw [actual211];exact lin_L1 _ _ _ w.vec_pos
set_option maxHeartbeats 1500000 in
theorem algebra211(w:Distances):
    value w.vec (c211vec w.a w.b w.d) (e211vec w.a w.b w.d)=v211 w.a w.b w.d:=by
  rcases w with ⟨a,b,d,A,B,D,AB,AD,BD⟩
  unfold value Distances.vec c211vec e211vec v211
  simp [Fin.sum_univ_three]
  unfold DefectQuarticZPartial.c211 e211 s211
  try unfold sep
  -- Factor differences of squares before clearing denominators.
  simp only [show b^2-a^2=(b-a)*(b+a) by ring,show d^2-a^2=(d-a)*(d+a) by ring,
    show d^2-b^2=(d-b)*(d+b) by ring,show a^2-b^2=-(b-a)*(b+a) by ring,
    show a^2-d^2=-(d-a)*(d+a) by ring,show b^2-d^2=-(d-b)*(d+b) by ring]
  field_simp [A.ne',B.ne',D.ne',sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AD.symm,
    sub_ne_zero.mpr BD.symm,show a+b≠0 by positivity,show a+d≠0 by positivity,
    show b+d≠0 by positivity,show b+a≠0 by positivity,show d+a≠0 by positivity,
    show d+b≠0 by positivity] <;>ring
theorem integral211(w:Distances):(∫z in Ioi (0:ℝ),m211 w.a w.b w.d z)=π*v211 w.a w.b w.d:=by
  rw [actual211,lin_integral _ _ _ w.vec_pos,algebra211]
#print axioms integral211

def m212(a b d z:ℝ):ℝ:=z^4/((den a z)^2*(den b z)*(den d z)^2)
def c212vec(a b d:ℝ):Fin 3→ℝ:=![c212 (a^2) (b^2) (d^2),s212 (b^2) (a^2) (d^2),c212 (d^2) (b^2) (a^2)]
def e212vec(a b d:ℝ):Fin 3→ℝ:=![e212 (a^2) (b^2) (d^2),0,e212 (d^2) (b^2) (a^2)]
def v212(a b d:ℝ):ℝ:=(2*a*b+a*d+b^2+2*b*d)/(4*(a+b)^2*(a+d)^3*(b+d)^2)

theorem actual212(w:Distances):m212 w.a w.b w.d=lin w.vec (c212vec w.a w.b w.d) (e212vec w.a w.b w.d):=by
  funext z
  have F:=frac212 (z^2) (w.a^2) (w.b^2) (w.d^2) w.AB2 w.AD2 w.BD2
    (by positivity [w.A]) (by positivity [w.B]) (by positivity [w.D])
  unfold m212 lin Distances.vec c212vec e212vec k1 k2 den
  simp [Fin.sum_univ_three]
  -- All factors appear in the checked partial fraction identity.
  convert F using 1 <;>ring

theorem L1_212(w:Distances):IntegrableOn (m212 w.a w.b w.d) (Ioi 0):=by
  rw [actual212];exact lin_L1 _ _ _ w.vec_pos
set_option maxHeartbeats 1500000 in
theorem algebra212(w:Distances):
    value w.vec (c212vec w.a w.b w.d) (e212vec w.a w.b w.d)=v212 w.a w.b w.d:=by
  rcases w with ⟨a,b,d,A,B,D,AB,AD,BD⟩
  unfold value Distances.vec c212vec e212vec v212
  simp [Fin.sum_univ_three]
  unfold DefectQuarticZPartial.c212 e212 s212
  try unfold sep
  -- Factor differences of squares before clearing denominators.
  simp only [show b^2-a^2=(b-a)*(b+a) by ring,show d^2-a^2=(d-a)*(d+a) by ring,
    show d^2-b^2=(d-b)*(d+b) by ring,show a^2-b^2=-(b-a)*(b+a) by ring,
    show a^2-d^2=-(d-a)*(d+a) by ring,show b^2-d^2=-(d-b)*(d+b) by ring]
  field_simp [A.ne',B.ne',D.ne',sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AD.symm,
    sub_ne_zero.mpr BD.symm,show a+b≠0 by positivity,show a+d≠0 by positivity,
    show b+d≠0 by positivity,show b+a≠0 by positivity,show d+a≠0 by positivity,
    show d+b≠0 by positivity] <;>ring
theorem integral212(w:Distances):(∫z in Ioi (0:ℝ),m212 w.a w.b w.d z)=π*v212 w.a w.b w.d:=by
  rw [actual212,lin_integral _ _ _ w.vec_pos,algebra212]
#print axioms integral212

def m222(a b d z:ℝ):ℝ:=z^6/((den a z)^2*(den b z)^2*(den d z)^2)
def c222vec(a b d:ℝ):Fin 3→ℝ:=![c222 (a^2) (b^2) (d^2),c222 (b^2) (a^2) (d^2),c222 (d^2) (a^2) (b^2)]
def e222vec(a b d:ℝ):Fin 3→ℝ:=![e222 (a^2) (b^2) (d^2),e222 (b^2) (a^2) (d^2),e222 (d^2) (a^2) (b^2)]
def v222(a b d:ℝ):ℝ:=(a^2*b^2+3*a^2*b*d+a^2*d^2+3*a*b^2*d+3*a*b*d^2+b^2*d^2)/(4*(a+b)^3*(a+d)^3*(b+d)^3)

theorem actual222(w:Distances):m222 w.a w.b w.d=lin w.vec (c222vec w.a w.b w.d) (e222vec w.a w.b w.d):=by
  funext z
  have F:=frac222 (z^2) (w.a^2) (w.b^2) (w.d^2) w.AB2 w.AD2 w.BD2
    (by positivity [w.A]) (by positivity [w.B]) (by positivity [w.D])
  unfold m222 lin Distances.vec c222vec e222vec k1 k2 den
  simp [Fin.sum_univ_three]
  -- All factors appear in the checked partial fraction identity.
  convert F using 1 <;>ring

theorem L1_222(w:Distances):IntegrableOn (m222 w.a w.b w.d) (Ioi 0):=by
  rw [actual222];exact lin_L1 _ _ _ w.vec_pos
set_option maxHeartbeats 1500000 in
theorem algebra222(w:Distances):
    value w.vec (c222vec w.a w.b w.d) (e222vec w.a w.b w.d)=v222 w.a w.b w.d:=by
  rcases w with ⟨a,b,d,A,B,D,AB,AD,BD⟩
  unfold value Distances.vec c222vec e222vec v222
  simp [Fin.sum_univ_three]
  unfold DefectQuarticZPartial.c222 e222 sep
  -- Factor differences of squares before clearing denominators.
  simp only [show b^2-a^2=(b-a)*(b+a) by ring,show d^2-a^2=(d-a)*(d+a) by ring,
    show d^2-b^2=(d-b)*(d+b) by ring,show a^2-b^2=-(b-a)*(b+a) by ring,
    show a^2-d^2=-(d-a)*(d+a) by ring,show b^2-d^2=-(d-b)*(d+b) by ring]
  field_simp [A.ne',B.ne',D.ne',sub_ne_zero.mpr AB.symm,sub_ne_zero.mpr AD.symm,
    sub_ne_zero.mpr BD.symm,show a+b≠0 by positivity,show a+d≠0 by positivity,
    show b+d≠0 by positivity,show b+a≠0 by positivity,show d+a≠0 by positivity,
    show d+b≠0 by positivity] <;>ring
theorem integral222(w:Distances):(∫z in Ioi (0:ℝ),m222 w.a w.b w.d z)=π*v222 w.a w.b w.d:=by
  rw [actual222,lin_integral _ _ _ w.vec_pos,algebra222]
#print axioms integral222
end AdS5CFT4.Localization.DefectQuarticZClosed
