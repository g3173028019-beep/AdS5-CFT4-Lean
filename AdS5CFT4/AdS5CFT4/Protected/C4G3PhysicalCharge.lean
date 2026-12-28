import AdS5CFT4.Protected.C4G3Measured
/-! Original real H3∧F3 charge convention for the polarized C4
vertex. Because three-forms anticommute, G∧Gbar contains exactly
−2i H∧F with G=(F−τ H)/sqrt(Imτ), independent of constant τ.
The IIB pseudoaction's overall coefficient and selfdual completion
are physical inputs, not inferred from this local wedge alone. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Complex Finset
open scoped Classical ComplexConjugate

theorem physical_antisym{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 physicalTop L h U Z Y C B x= -physicalTop L h U Y Z B C x:=by
 rw [physical_top_read hL _ _ _ _ _ _ _ hC hB hZ hY,physical_top_read hL _ _ _ _ _ _ _ hB hC hY hZ]
 rw [top_swap,top_swap]
 ring

def nsCharge(a b:ℝ):ℂ:= -(a+b*Complex.I)/(Real.sqrt b:ℂ)
def rrCharge(b:ℝ):ℂ:=1/(Real.sqrt b:ℂ)

theorem actual_CHARGE{b:ℝ}(hb:0<b)(a:ℝ):
 nsCharge a b*conj (rrCharge b)-rrCharge b*conj (nsCharge a b)= -2*Complex.I:=by
 unfold nsCharge rrCharge
 simp only [map_div₀,map_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_one]
 have H:(Real.sqrt b:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hb).ne'
 have Q:(Real.sqrt b:ℂ)^2=(b:ℂ):=by exact_mod_cast Real.sq_sqrt hb.le
 field_simp [H]
 linear_combination 2*Complex.I*Q

/-- On the literal alternating physicalTop the two charge-polarized
mixed terms restore precisely the original H∧F coefficient. -/
theorem physical_real_vertex{L b:ℝ}(hL:0<L)(hb:0<b)(a:ℝ)
 (h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 (Complex.I/2)*(nsCharge a b*conj (rrCharge b)*physicalTop L h U Y Z B C x+
   rrCharge b*conj (nsCharge a b)*physicalTop L h U Z Y C B x)=
 physicalTop L h U Y Z B C x:=by
 rw [physical_antisym hL _ _ _ _ _ _ _ hB hC hY hZ]
 rw [show nsCharge a b*conj (rrCharge b)*physicalTop L h U Y Z B C x+
   rrCharge b*conj (nsCharge a b)*(-physicalTop L h U Y Z B C x)=
  (nsCharge a b*conj (rrCharge b)-rrCharge b*conj (nsCharge a b))*physicalTop L h U Y Z B C x by ring,actual_CHARGE hb]
 rw [←mul_assoc,show Complex.I/2*(-2*Complex.I)=1 by
  calc _= -(Complex.I*Complex.I):=by ring
       _=1:=by simp [Complex.I_mul_I],one_mul]

#print axioms physical_antisym
#print axioms actual_CHARGE
#print axioms physical_real_vertex
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
