import AdS5CFT4.Moduli.CoulombSoftRoot
/-! Actual zero-momentum Cartan-scalar cubic of a separated massive
transverse W mode. The heavy polarization is orthogonal both to the
original displacement and to this selected soft displacement. -/
noncomputable section
namespace AdS5CFT4.Moduli.SoftRoot
open Matrix Finset StaticForce
open scoped BigOperators ComplexConjugate Matrix

def shifted {N:ℕ}(x y:Positions N)(t:ℝ):Positions N:=fun i I=>x i I+t*y i I
def phys {N:ℕ}(g:ℝ)(x:Positions N):Positions N:=fun a I=>g*x a I

theorem displaced_phys {N:ℕ}(g:ℝ)(x y:Positions N)(t:ℝ)(a b:Fin N):
 displacement (phys g (shifted x y t)) a b =
 fun I=>g*(displacement x a b I+t*displacement y a b I):=by
 ext I;unfold displacement phys shifted;ring

theorem actual_shifted_potential {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N){a b:Fin N}(ab:a≠b)
 (u:RealSix)(U:massSq u=1)(D:dot (displacement x a b) u=0)
 (H:dot (displacement y a b) u=0)(t:ℝ)(w:ℂ):
 scalarPotential g (shiftedScalars (phys g (shifted x y t)) (heavy g a b u w) 1)=
 (physicalMass g (shifted x y t) a b)^2*Complex.normSq w:=by
 have O:dot (displacement (phys g (shifted x y t)) a b) u=0:=by
  rw [displaced_phys]
  have E:dot (fun I=>g*(displacement x a b I+t*displacement y a b I)) u=
    g*(dot (displacement x a b) u+t*dot (displacement y a b) u):=by
   unfold dot
   simp only [mul_add,add_mul,sum_add_distrib,mul_sum]
   congr 1 <;> (apply sum_congr rfl;intro I _;ring)
  simp [E,D,H]
 rw [potential_exact gp.ne' _ ab u U O]
 congr 1
 have P:0≤massSq (displacement (phys g (shifted x y t)) a b):=sum_nonneg fun I _=>sq_nonneg _
 exact (Real.sq_sqrt P).symm

def softGradient {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N):ℝ:=
 ∑i,∑I,scalarCharge g x a b i I*y i I

def cubicVertex {N:ℕ}(g:ℝ)(x y:Positions N)(a b:Fin N):ℝ:=
 2*physicalMass g x a b*softGradient g x y a b

theorem actual_cubic_derivative {N:ℕ}{g:ℝ}(gp:0<g)(x y:Positions N)
 {a b:Fin N}(ab:a≠b)(sep:displacement x a b≠0)
 (u:RealSix)(U:massSq u=1)(D:dot (displacement x a b) u=0)
 (H:dot (displacement y a b) u=0)(w:ℂ):
 HasDerivAt (fun t=>scalarPotential g (shiftedScalars (phys g (shifted x y t))
   (heavy g a b u w) 1)) (cubicVertex g x y a b*Complex.normSq w) 0:=by
 simp_rw [actual_shifted_potential gp x y ab u U D H]
 have J := (root_mass_gradient gp x y a b sep).pow 2 |>.mul_const (Complex.normSq w)
 convert J using 1
 · rfl
 · simp [cubicVertex,softGradient]

#print axioms actual_cubic_derivative
end AdS5CFT4.Moduli.SoftRoot
