import AdS5CFT4.Protected.TauG3ProductBilinear
/-! Actual product three-form bilinear. Separate the algebraic
two-bidegree finite sum from the original product exterior derivative
so the local geometric contraction is explicit. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauCubic
open Complex Finset
open scoped Classical ComplexConjugate

def parts (A B C D:Coeff):ComplexSlots:=fun I J=>
 (if I.card=3 ∧ J.card=0 then A I*B J else 0)+
 (if I.card=2 ∧ J.card=1 then C I*D J else 0)

lemma factor_sum (a b:ℝ)(A B C D E F G H:Coeff):
 ((a^5:ℝ):ℂ)*metricBilinear a b (parts A B C D) (parts E F G H)=
 bilinear a 3 A E*spherePair b 0 B F+
 bilinear a 2 C G*spherePair b 1 D H :=by
 let Q (p:ℕ)(U V:Coeff)(I:Slot) : ℂ:=
  if I.card=p then (hScale a p:ℂ)*(timeSign I:ℂ)*U I*V I else 0
 let R (q:ℕ)(U V:Coeff)(J:Slot) : ℂ:=
  if J.card=q then U J*V J/(((b^2)^q:ℝ):ℂ) else 0
 calc
  _ = ∑I:Slot, ∑J:Slot,(Q 3 A E I * R 0 B F J+Q 2 C G I*R 1 D H J) := by
   unfold metricBilinear
   rw [mul_sum]
   apply sum_congr rfl
   intro I _
   rw [mul_sum]
   apply sum_congr rfl
   intro J _
   simpa only [parts,Q,R,mul_assoc] using point_split a b (A I) (B J) (C I) (D J) (E I) (F J) (G I) (H J) I J
  _ = (∑I:Slot,Q 3 A E I)*(∑J:Slot,R 0 B F J)+
      (∑I:Slot,Q 2 C G I)*(∑J:Slot,R 1 D H J) :=by
   simp_rw [sum_add_distrib,←mul_sum,←sum_mul]
  _ = _ :=by rw [actual_bilinear,actual_bilinear]; rfl

lemma original_parts(B:Field)(Y:Chart→ℂ)(x:ProductChart)
 (hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2):
 (fun I J=>d10 (productField 2 0 B (yField Y)) x I J)=
 parts (d5 B x.1) (yField Y x.2) (B x.1) (d5 (yField Y) x.2):=by
 funext I J
 rw [potential_read B Y x I J hB hY]
 rfl

theorem actual_external_bilinear(L:ℝ)(B C:Field)(Y Z:Chart→ℂ)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)(hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 (((aScale L x.1)^5:ℝ):ℂ)*metricBilinear (aScale L x.1) (sScale L x.2)
   (fun I J=>d10 (productField 2 0 B (yField Y)) x I J)
   (fun I J=>d10 (productField 2 0 C (yField Z)) x I J)=
 bilinear (aScale L x.1) 3 (d5 B x.1) (d5 C x.1)*
  spherePair (sScale L x.2) 0 (yField Y x.2) (yField Z x.2)+
 bilinear (aScale L x.1) 2 (B x.1) (C x.1)*
  spherePair (sScale L x.2) 1 (d5 (yField Y) x.2) (d5 (yField Z) x.2):=by
 rw [original_parts B Y x hB hY,original_parts C Z x hC hZ,factor_sum]

#print axioms actual_external_bilinear
end AdS5CFT4.Protected.KK.ThreeForm.TauCubic
