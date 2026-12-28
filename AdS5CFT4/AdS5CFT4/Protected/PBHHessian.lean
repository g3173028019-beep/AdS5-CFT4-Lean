import AdS5CFT4.Protected.PBHSecondCoefficient

/-! The second actual PBH coefficient is the covariant
Hessian ∇_i∇_j σ. Derive the boundary gradient's derivative
from the genuine lowered-gradient identity, not just assigning
formal Christoffel terms. Symmetric second derivatives of σ
are explicit local smoothness input. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset
open scoped BigOperators Topology
structure HessRegular(D:LocalFG) where
  hess:X→M
  actual:∀x i j,HasDerivAt (fun t=>Dx D.sigma (shift x i t) j) (hess x i j) 0
  symmetric:∀x i j,hess x i j=hess x j i

def g₀(D:LocalFG)(x:X):M:=D.g 0 x
def inv₀(D:LocalFG)(x:X):M:=D.inv 0 x
def dg₀(D:LocalFG)(x:X)(k i j:B):ℝ:=Dx (fun y=>g₀ D y i j) x k
def lowGamma(D:LocalFG)(x:X)(k i j:B):ℝ:=(dg₀ D x i k j+dg₀ D x j i k-dg₀ D x k i j)/2
def gamma(D:LocalFG)(x:X)(k i j:B):ℝ:=∑l:B,inv₀ D x k l*lowGamma D x l i j
def covHess(D:LocalFG)(S:HessRegular D)(x:X)(i j:B):ℝ:=S.hess x i j-∑k:B,lowGamma D x k i j*grad D 0 x k

lemma dg_sym(D:LocalFG)(x:X)(k i j:B):dg₀ D x k i j=dg₀ D x k j i:=by
  unfold dg₀ Dx g₀
  simp_rw [D.symmetric 0 _ i j]
lemma inv_left(D:LocalFG)(x:X)(i j:B):
    (∑k:B,inv₀ D x i k*g₀ D x k j)=if i=j then 1 else 0:=by
  calc
    _=(∑k:B,D.g 0 x j k*D.inv 0 x k i):=by
      apply sum_congr rfl;intro k _;unfold inv₀ g₀;rw [D.inverse_symmetric 0 x i k,D.symmetric 0 x k j];ring
    _=(D.g 0 x*D.inv 0 x) j i:=rfl
    _=_:=by rw [D.inverse];simp [Matrix.one_apply,eq_comm]
lemma grad_derivative_read(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(i j:B):
    (∑k:B,(dg₀ D x i j k*grad D 0 x k+g₀ D x j k*H.G 0 x k i))=S.hess x i j:=by
  have J:∀k:B,HasDerivAt (fun t=>g₀ D (shift x i t) j k*grad D 0 (shift x i t) k)
      (dg₀ D x i j k*grad D 0 x k+g₀ D x j k*H.G 0 x k i) 0:=by
    intro k
    have A:=(D.spatial_diff 0 x j k i).hasDerivAt
    have B:=(H.actual 0 x k i 0)
    convert A.mul B using 1 <;> simp [dg₀,g₀,Dx,shift_zero,Pi.mul_apply]
    funext t;rfl
  have L:=HasDerivAt.fun_sum (u:=univ) (fun k _=>J k)
  have E:(fun t:ℝ=>∑k:B,g₀ D (shift x i t) j k*grad D 0 (shift x i t) k)=
      (fun t=>Dx D.sigma (shift x i t) j):=by
    funext t;exact grad_lower D 0 (shift x i t) j
  rw [E] at L
  simpa only [Pi.add_apply,Pi.mul_apply] using L.deriv.symm.trans (S.actual x i j).deriv

theorem actual_gradLie_hessian(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(i j:B):
    gradLie₀ D H x i j=2*covHess D S x i j:=by
  have E:gradLie₀ D H x i j=∑k:B,(
    (dg₀ D x i j k*grad D 0 x k+g₀ D x j k*H.G 0 x k i)+
    (dg₀ D x j i k*grad D 0 x k+g₀ D x i k*H.G 0 x k j)-2*(lowGamma D x k i j*grad D 0 x k)):=by
    unfold gradLie₀ lowGamma
    apply sum_congr rfl;intro k _
    rw [dg_sym D x i k j,D.symmetric 0 x k j]
    unfold dg₀ g₀;ring
  rw [E,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,grad_derivative_read D H S x i j,grad_derivative_read D H S x j i,S.symmetric x j i]
  unfold covHess;ring

theorem actual_PBH_Hessian(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(E:FGLimit D)(L:ℝ)(hL:0<L)(x:X)(i j:B):
    Filter.Tendsto (fun z:ℝ=>(Lie D L z x (tang i) (tang j)/warp L z-2*D.sigma x*D.g 0 x i j)/z^2)
      (𝓝[>] 0) (𝓝 (covHess D S x i j)):=by
  have J:=actual_PBH_second D H E L hL x i j
  rw [actual_gradLie_hessian D H S x i j] at J
  convert J using 1 <;>ring
#print axioms grad_derivative_read
#print axioms actual_gradLie_hessian
#print axioms actual_PBH_Hessian
end AdS5CFT4.Protected.PBH
