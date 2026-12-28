import AdS5CFT4.Moduli.CoulombStaticRootCharge
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Scalar charge is the derivative of the actual separated W mass
under arbitrary finite Cartesian Cartan shifts, including all six scalars. -/
noncomputable section
namespace AdS5CFT4.Moduli.StaticForce
open Finset
open scoped BigOperators

theorem mass_pos {d:RealSix}(h:d≠0):0<massSq d:=
  lt_of_le_of_ne (sum_nonneg (fun i _=>sq_nonneg (d i))) (Ne.symm (massSq_ne_of_nonzero h))

def unitD(d:RealSix):RealSix:=fun I=>d I/Real.sqrt (massSq d)

theorem unitD_sq {d:RealSix}(h:d≠0):dot (unitD d) (unitD d)=1:=by
  unfold dot unitD
  simp_rw [←mul_div_mul_comm,←sq]
  rw [←sum_div,←massSq,Real.sq_sqrt (mass_pos h).le,div_self (mass_pos h).ne']

theorem scaled_massSq (g:ℝ)(d:RealSix):massSq (fun I=>g*d I)=g^2*massSq d:=by
  unfold massSq
  simp_rw [mul_pow]
  rw [mul_sum]

def physicalMass {N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N):ℝ:=
  Real.sqrt (massSq (displacement (fun i I=>g*x i I) a b))

theorem physical_mass_exact {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)(a b:Fin N):
    physicalMass g x a b=g*Real.sqrt (massSq (displacement x a b)):=by
  unfold physicalMass
  have E:displacement (fun i I=>g*x i I) a b=fun I=>g*displacement x a b I:=by
    ext I;unfold displacement;ring
  rw [E,scaled_massSq,Real.sqrt_mul (sq_nonneg g),Real.sqrt_sq gp.le]

def scalarCharge {N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N)(i:Fin N)(I:Fin 6):ℝ:=
  g*root a b i*unitD (displacement x a b) I

theorem scalar_source_product {N:ℕ}(g:ℝ)(x:Positions N)(a b c d:Fin N):
    (∑ i,∑ I,scalarCharge g x a b i I*scalarCharge g x c d i I)=
      g^2*dot (root a b) (root c d)*
      dot (unitD (displacement x a b)) (unitD (displacement x c d)):=by
  unfold scalarCharge dot
  rw [sum_comm]
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl;intro I _
  apply sum_congr rfl;intro i _;ring

theorem scalar_shift_projection {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N):
    (∑ i,∑ I,scalarCharge g x a b i I*y i I)=
      g*dot (unitD (displacement x a b)) (displacement y a b):=by
  rw [sum_comm]
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl;intro I _
  have E:(∑i,scalarCharge g x a b i I*y i I)=
      g*unitD (displacement x a b) I*dot (root a b) (fun i=>y i I):=by
    unfold scalarCharge dot
    rw [mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E,root_pair,displacement];ring

theorem unitD_reverse(d:RealSix):unitD (fun I=> -d I)=fun I=> -unitD d I:=by
  have E:massSq (fun I=> -d I)=massSq d:=by simp [massSq]
  ext I
  simp [unitD,E,neg_div]

theorem root_mass_gradient {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N)(a b:Fin N)
    (h:displacement x a b≠0):
    HasDerivAt (fun t:ℝ=>physicalMass g (fun i I=>x i I+t*y i I) a b)
      (∑ i,∑ I,scalarCharge g x a b i I*y i I) 0:=by
  simp_rw [physical_mass_exact gp]
  let d:=displacement x a b
  let v:=displacement y a b
  have E(t:ℝ):displacement (fun i I=>x i I+t*y i I) a b=fun I=>d I+t*v I:=by
    ext I;unfold d v displacement;ring
  simp_rw [E]
  have P(I:Fin 6):HasDerivAt (fun t:ℝ=>(d I+t*v I)^2) (2*d I*v I) 0:=by
    have Q:=(((hasDerivAt_id 0).mul_const (v I)).const_add (d I)).pow 2
    convert Q using 1
    · rfl
    · simp
  have S:HasDerivAt (fun t:ℝ=>massSq (fun I=>d I+t*v I))
      (∑ I,2*d I*v I) 0:=by
    exact HasDerivAt.fun_sum (fun I _=>P I)
  have nz:massSq (fun I=>d I+0*v I)≠0:=by simpa using (mass_pos h).ne'
  have T:HasDerivAt (fun t:ℝ=>g*Real.sqrt (massSq (fun I=>d I+t*v I)))
      (g*((∑ I,2*d I*v I)/(2*Real.sqrt (massSq d)))) 0:=by
    simpa using (S.sqrt nz).const_mul g
  rw [scalar_shift_projection]
  convert T using 1
  unfold dot unitD
  change g*(∑ i,d i/Real.sqrt (massSq d)*v i)=_
  rw [sum_div]
  congr 1
  apply sum_congr rfl;intro i _
  field_simp [(Real.sqrt_pos.mpr (mass_pos h)).ne'] <;>ring

#print axioms physical_mass_exact
#print axioms scalar_source_product
#print axioms root_mass_gradient
end AdS5CFT4.Moduli.StaticForce
