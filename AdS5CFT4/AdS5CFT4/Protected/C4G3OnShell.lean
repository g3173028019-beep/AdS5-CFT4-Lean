import AdS5CFT4.Protected.C4G3TopDegree
import AdS5CFT4.Protected.TauG3BilinearMass
/-! The original external wedge of the C4-containing vertex in a
genuine signed-mass G3 first-order eigenmode. Actual Lorentz Hodge
metric-pair conversion, not an assumed effective scalar coupling. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Complex Finset Action TauCubic
open scoped Classical ComplexConjugate

lemma sort_complement:∀K:Slot,K.card=3→sort5 K Kᶜ=sort5 Kᶜ K:=by decide +kernel

theorem top_swap(D B:Coeff):topWedge 3 D B=topWedge 2 B D:=by
 unfold topWedge
 rw [←Equiv.sum_comp Action.complementEquiv (fun K:Slot=>if K.card=2 then (sort5 K Kᶜ:ℂ)*B K*D Kᶜ else 0)]
 apply sum_congr rfl
 intro K _
 change (if K.card=3 then _ else 0)=if Kᶜ.card=2 then (sort5 Kᶜ (Kᶜ)ᶜ:ℂ)*B Kᶜ*D (Kᶜ)ᶜ else 0
 rw [compl_compl]
 by_cases H:K.card=3
 · simp only [H,if_true,show Kᶜ.card=2 by simp [card_compl,H]]
   rw [sort_complement K H];ring
 · have N:Kᶜ.card≠2:=by rw [card_compl];simp;omega
   simp [H,N]

theorem actual_mass_wedge{L:ℝ}(hL:0<L)(x:Chart)(hx:0<x 4)(B C:Field)(m:ℝ)
 (hB:massOp L B=cscale (m:ℂ) B):
 topWedge 3 (d5 B x) (C x)=Complex.I*(m:ℂ)*bilinear (aScale L x) 2 (C x) (B x):=by
 rw [top_swap]
 have E:=physical_wedge (positive_a hL hx).ne' (fun I=>conj (C x I)) (d5 B x)
 have J:Istar (aScale L x) (d5 B x)=(fun I=>(m:ℂ)*B x I):=congrFun hB x
 rw [J] at E
 change bilinear (aScale L x) 2 (C x) (fun I=>(m:ℂ)*B x I)= -Complex.I*wedge23 (fun I=>conj (conj (C x I))) (d5 B x) at E
 simp only [Complex.conj_conj] at E
 rw [bilinear_right] at E
 change (m:ℂ)*bilinear (aScale L x) 2 (C x) (B x)= -Complex.I*topWedge 2 (C x) (d5 B x) at E

 calc
  _=Complex.I*(-Complex.I*topWedge 2 (C x) (d5 B x)):=by rw [←mul_assoc,mul_neg,Complex.I_mul_I];simp
  _= _ :=by rw [←E];ring

#print axioms actual_mass_wedge
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
