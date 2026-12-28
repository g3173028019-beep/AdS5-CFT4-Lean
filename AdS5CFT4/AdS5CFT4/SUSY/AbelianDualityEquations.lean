import AdS5CFT4.SUSY.AbelianDualityMoebius
/-! Actual Maxwell local first-order equations on fields.
Use genuine coordinate-update derivatives of F and G and
the constant duality coefficients; dF=dG=0 are the Bianchi
and variational Euler equations (original canonical row
derived independently). No globally defined dual potential,
quantized flux or functional measure is assumed. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.AbelianDual
open BoundaryFree (eps)
abbrev Point:=Ix→ℝ
abbrev Field:=Point→Form
def d3(F:Field)(q:Point)(i j k:Ix):ℝ:=
 deriv (fun t=>F (Function.update q i t) j k) (q i)+
 deriv (fun t=>F (Function.update q j t) k i) (q j)+
 deriv (fun t=>F (Function.update q k t) i j) (q k)
def Regular(F:Field):Prop:=∀q:Point,∀i j k:Ix,DifferentiableAt ℝ (fun t=>F (Function.update q i t) j k) (q i)
def Closed(F:Field):Prop:=∀q i j k,d3 F q i j k=0
theorem actual_d_linear(F G:Field)(a b:ℝ)(hf:Regular F)(hg:Regular G)(q:Point)(i j k:Ix):
 d3 (fun q j k=>a*F q j k+b*G q j k) q i j k=a*d3 F q i j k+b*d3 G q i j k:=by
 have D:∀i j k:Ix,deriv (fun t=>a*F (Function.update q i t) j k+b*G (Function.update q i t) j k) (q i)=
  a*deriv (fun t=>F (Function.update q i t) j k) (q i)+b*deriv (fun t=>G (Function.update q i t) j k) (q i):=by
   intro i j k
   change deriv ((fun t=>a*F (Function.update q i t) j k)+(fun t=>b*G (Function.update q i t) j k)) (q i)=_
   rw [deriv_add ((hf q i j k).const_mul a) ((hg q i j k).const_mul b),deriv_const_mul_field,deriv_const_mul_field]
 unfold d3
 rw [D,D,D];ring
theorem actual_duality_closed(M:SL)(x:ℝ){y:ℝ}(hy:0<y)(E B:Point→V)
 (hf:Regular (fun q=>form (E q) (B q)))(hg:Regular (fun q=>dualForm x y (E q) (B q)))
 (F:Closed (fun q=>form (E q) (B q)))(G:Closed (fun q=>dualForm x y (E q) (B q))):
 Closed (fun q=>form (newE M x y (E q) (B q)) (newB M x y (E q) (B q)))∧
 Closed (fun q=>dualForm (newX M x y) (newY M x y)
   (newE M x y (E q) (B q)) (newB M x y (E q) (B q))):=by
 constructor
 · have A:(fun q=>form (newE M x y (E q) (B q)) (newB M x y (E q) (B q)))=
    fun q i j=>M.c*dualForm x y (E q) (B q) i j+M.d*form (E q) (B q) i j:=by
      funext q i j;exact actual_Fprime M x y (E q) (B q) i j
   rw [A]
   intro q i j k
   rw [actual_d_linear _ _ _ _ hg hf,G,F,mul_zero,mul_zero,add_zero]
 · have A:(fun q=>dualForm (newX M x y) (newY M x y) (newE M x y (E q) (B q)) (newB M x y (E q) (B q)))=
    fun q i j=>M.a*dualForm x y (E q) (B q) i j+M.b*form (E q) (B q) i j:=by
      funext q i j;exact actual_Gprime M x hy (E q) (B q) i j
   rw [A]
   intro q i j k
   rw [actual_d_linear _ _ _ _ hg hf,G,F,mul_zero,mul_zero,add_zero]
def curl(J:Fin 3→V)(i:Fin 3):ℝ:=∑j:Fin 3,∑k:Fin 3,eps i j k*J j k
def divV(J:Fin 3→V):ℝ:=∑j:Fin 3,J j j
def dJet(dtE dtB:V)(dxE dxB:Fin 3→V)(k:Ix):Form:=
 match k with
 | .inl _=>form dtE dtB
 | .inr i=>form (dxE i) (dxB i)
def bianchi(dtE dtB:V)(dxE dxB:Fin 3→V)(i j k:Ix):ℝ:=
 dJet dtE dtB dxE dxB i j k+dJet dtE dtB dxE dxB j k i+dJet dtE dtB dxE dxB k i j
theorem actual_spatial_closure(dtE dtB:V)(dxE dxB:Fin 3→V):
 bianchi dtE dtB dxE dxB (.inr 0) (.inr 1) (.inr 2)=divV dxB:=by
 simp [bianchi,dJet,form,eps,divV,Fin.sum_univ_three]
theorem actual_temporal_closure(dtE dtB:V)(dxE dxB:Fin 3→V)(i:Fin 3):
 bianchi dtE dtB dxE dxB (.inl ()) (.inr (i+1)) (.inr (i+2))=dtB i-curl dxE i:=by
 fin_cases i <;>simp [bianchi,dJet,form,eps,curl,Fin.sum_univ_three] <;>ring
#print axioms actual_d_linear
#print axioms actual_duality_closed
#print axioms actual_spatial_closure
#print axioms actual_temporal_closure
end AdS5CFT4.SUSY.AbelianDual
