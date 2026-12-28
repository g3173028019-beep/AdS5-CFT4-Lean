import AdS5CFT4.Protected.TwoFormActionDiagonal
import AdS5CFT4.Protected.CompactBFNormalization
import AdS5CFT4.Protected.CompactBFReal

/-! Absolute compact BF term from the selected real quadratic action.
Use the previously checked canonical kinetic sign and metric-free
RR first-order wedge for M=i*d, actual 10d k=0 EOM coefficient 4/L.
The canonical complex action is the symmetrized quadratic whose Euler
operator was fixed by that equation; its overall kinetic coefficient
η is the independently normalized ten-dimensional G3 action. This
treats the self-dual F5 at the level of its genuine EOM, rather than
naively reducing one half of the IIB pseudoaction and losing a factor 2. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.CompactBF
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm.Action
open scoped BigOperators ComplexConjugate
abbrev RealCoeff:=Slot→ℝ
def compactCoeff(t gs:ℝ)(b c:RealCoeff):Coeff:=fun I=>Complex.ofReal (t*b I)+Complex.I*Complex.ofReal (t*gs*c I)
def realPair(a:ℝ)(p:ℕ)(b c:RealCoeff):ℝ:=∑I:Slot,if I.card=p then hScale a p*timeSign I*b I*c I else 0
def realWedge(b d:RealCoeff):ℝ:=∑I:Slot,if I.card=2 then (sort5 I Iᶜ:ℝ)*b I*d Iᶜ else 0
lemma compactCoeff_re(t gs:ℝ)(b c:RealCoeff)(I:Slot):(compactCoeff t gs b c I).re=t*b I:=by simp [compactCoeff]
lemma compactCoeff_im(t gs:ℝ)(b c:RealCoeff)(I:Slot):(compactCoeff t gs b c I).im=t*gs*c I:=by simp [compactCoeff]
lemma actual_compact_kinetic(a:ℝ)(p:ℕ)(t gs:ℝ)(b c:RealCoeff):
 (pair a p (compactCoeff t gs b c) (compactCoeff t gs b c)).re=
 t^2*realPair a p b b+(t*gs)^2*realPair a p c c:=by
 unfold pair realPair
 change Complex.reCLM (∑I:Slot,if I.card=p then (hScale a p:ℂ)*(timeSign I:ℂ)*conj (compactCoeff t gs b c I)*compactCoeff t gs b c I else 0)=_
 rw [map_sum,mul_sum,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro I hi
 by_cases H:I.card=p
 · simp only [H,ite_true]
   change ((hScale a p:ℂ)*(timeSign I:ℂ)*conj (compactCoeff t gs b c I)*compactCoeff t gs b c I).re=_
   simp [Complex.mul_re,Complex.mul_im,compactCoeff_re,compactCoeff_im]
   ring
 · simp [H]
lemma actual_compact_wedge(t gs:ℝ)(b c db dc:RealCoeff):
 (wedge23 (fun I=>conj (compactCoeff t gs b c I)) (compactCoeff t gs db dc)).im=
 t^2*gs*(realWedge b dc-realWedge c db):=by
 unfold wedge23 realWedge
 change Complex.imCLM (∑I:Slot,if I.card=2 then (sort5 I Iᶜ:ℂ)*conj (compactCoeff t gs b c I)*compactCoeff t gs db dc Iᶜ else 0)=_
 rw [map_sum,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
 apply sum_congr rfl;intro I hi
 by_cases H:I.card=2
 · simp only [H,ite_true]
   change ((sort5 I Iᶜ:ℂ)*conj (compactCoeff t gs b c I)*compactCoeff t gs db dc Iᶜ).im=_
   simp [Complex.mul_re,Complex.mul_im,compactCoeff_re,compactCoeff_im]
   ring
 · simp [H]
lemma actual_sym_re(a:ℝ)(B C:Coeff):(symPair a B C).re=(pair a 2 B C).re:=by
 unfold symPair
 rw [←pair_conjugate a 2 B C]
 have E:(pair a 2 B C+conj (pair a 2 B C))/2=(pair a 2 B C).re:=by apply Complex.ext <;>simp [Complex.div_re,Complex.div_im] <;>ring
 rw [E];simp
/-- Actual canonical action density, with compact physical local source
units. Its last term is the antisymmetrized BF wedge, not an ansatz with
N inserted by hand. The factor multiplying the standard c∧db form is
level once the explicit boundary derivative is isolated. -/
theorem actual_compact_density{a:ℝ}(ha:a≠0)(L G10 α gs:ℝ)(b c db dc:RealCoeff):
 η L G10*(quadratic a (4/L) 0 (compactCoeff (β α) gs b c) (Istar a (compactCoeff (β α) gs db dc))).re=
 -(aB L G10 α/2)*realPair a 3 db db-(aC L G10 α gs/2)*realPair a 3 dc dc+
 level L G10 α gs/2*(realWedge c db-realWedge b dc):=by
 unfold quadratic
 rw [original_kinetic_sign ha,Complex.sub_re,Complex.sub_re,Complex.neg_re]
 have H:(Complex.ofReal (4/L)*symPair a (compactCoeff (β α) gs b c) (Istar a (compactCoeff (β α) gs db dc))).re=
   (4/L)*(symPair a (compactCoeff (β α) gs b c) (Istar a (compactCoeff (β α) gs db dc))).re:=by
   simp [Complex.mul_re]
 rw [H,actual_sym_re,physical_wedge ha]
 have E(z:ℂ):(-Complex.I*z).re=z.im:=by simp [Complex.mul_re]
 rw [E,actual_compact_wedge,actual_compact_kinetic]
 unfold level aC aB
 simp;ring
#print axioms actual_compact_kinetic
#print axioms actual_compact_wedge
#print axioms actual_compact_density
end AdS5CFT4.Protected.KK.ThreeForm.CompactBF
