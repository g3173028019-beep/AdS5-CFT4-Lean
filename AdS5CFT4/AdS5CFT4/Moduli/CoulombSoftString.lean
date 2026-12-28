import AdS5CFT4.Moduli.CoulombSoftVertex
import AdS5CFT4.Moduli.StretchedString
/-! Independent F1 endpoint variation. The actual static NG integrand
cancels the D3 warp factor along a straight transverse segment.
The derivative below uses the resulting geometric length, not a
mass derivative supplied as a string-side premise. -/
noncomputable section
namespace AdS5CFT4.Moduli.SoftRoot
open Matrix Finset StaticForce Real
open scoped BigOperators

def softEnd {N:ℕ}(α g:ℝ)(x y:Positions N)(a:Fin N)(t:ℝ):D3Transverse:=
 branePosition α (phys g (shifted x y t) a)

def lengthEnergy {N:ℕ}(α g:ℝ)(x y:Positions N)(a b:Fin N)(t:ℝ):ℝ:=
 stringTension α*‖softEnd α g x y b t-softEnd α g x y a t‖

theorem length_formula {N:ℕ}{α g:ℝ}(ap:0<α)(gp:0<g)(x y:Positions N)(a b:Fin N)(t:ℝ):
 lengthEnergy α g x y a b t=
  g*sqrt (massSq (fun I=>displacement x a b I+t*displacement y a b I)):=by
 unfold lengthEnergy softEnd
 rw [open_string_mass ap (phys g (shifted x y t)),displaced_phys,scaled_massSq,
  Real.sqrt_mul (sq_nonneg g),Real.sqrt_sq gp.le]

theorem actual_length_derivative {N:ℕ}{α g:ℝ}(ap:0<α)(gp:0<g)(x y:Positions N)
 (a b:Fin N)(sep:displacement x a b≠0):
 HasDerivAt (lengthEnergy α g x y a b) (softGradient g x y a b) 0:=by
 rw [show lengthEnergy α g x y a b = (fun t=> g*sqrt (massSq (fun I=>displacement x a b I+t*displacement y a b I))) from funext (length_formula ap gp x y a b)]
 let d:=displacement x a b
 let h:=displacement y a b
 have Q(I:Fin 6):HasDerivAt (fun t:ℝ=>(d I+t*h I)^2) (2*d I*h I) 0:=by
  have J:=(((hasDerivAt_id 0).mul_const (h I)).const_add (d I)).pow 2
  convert J using 1
  · rfl
  · simp
 have S:HasDerivAt (fun t:ℝ=>massSq (fun I=>d I+t*h I)) (∑I,2*d I*h I) 0:=
  HasDerivAt.fun_sum (fun I _=>Q I)
 have E:massSq (fun I=>d I+0*h I)≠0:=by simpa using (mass_pos sep).ne'
 have J:HasDerivAt (fun t:ℝ=>g*sqrt (massSq (fun I=>d I+t*h I)))
   (g*((∑I,2*d I*h I)/(2*sqrt (massSq d)))) 0:=by
  simpa using (S.sqrt E).const_mul g
 rw [softGradient,scalar_shift_projection]
 convert J using 1
 dsimp [d,h,dot,unitD]
 rw [sum_div]
 congr 1
 apply sum_congr rfl;intro I _
 field_simp [(sqrt_pos.mpr (mass_pos sep)).ne'] <;> ring

theorem actual_NG_endpoint_derivative {N:ℕ}{α g:ℝ}(ap:0<α)(gp:0<g)(x y:Positions N)
 (a b:Fin N)(sep:displacement x a b≠0)(H:ℝ→ℝ→ℝ)
 (hH:∀ t s, s∈Set.Ioo (0:ℝ) 1 → 0<H t s):
 HasDerivAt (fun t=>f1Energy α (H t) (fun _=>0)
   (fun _=>softEnd α g x y b t-softEnd α g x y a t))
   (softGradient g x y a b) 0:=by
 have E(t:ℝ):f1Energy α (H t) (fun _=>0)
   (fun _=>softEnd α g x y b t-softEnd α g x y a t)=lengthEnergy α g x y a b t:=
  f1_straight_energy (H t) _ _ (hH t)
 simp_rw [E]
 exact actual_length_derivative ap gp x y a b sep

#print axioms actual_length_derivative
#print axioms actual_NG_endpoint_derivative
end AdS5CFT4.Moduli.SoftRoot
