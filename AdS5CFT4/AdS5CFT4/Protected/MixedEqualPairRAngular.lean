import AdS5CFT4.Protected.MixedEqualPairSpinResidue
import AdS5CFT4.Protected.MixedQuarticTensor
import AdS5CFT4.Protected.KKVectorSourceUnit
import AdS5CFT4.Protected.MixedKKVectorAngular

/-! Arbitrary p massless SO(6) vector angular source. The canonically
normalized generator has actual unit plane-rotation action and
its source is differentiated on the genuine homogeneous polarization
pairing. The sum uses the 15 independent generators once, not 30.
The spacetime derivative entering the already checked vector Witten
graph is separate from this internal derivative. Absolute kinetic
coupling is the independently measured ten-dimensional SO(2)
source normalization, and the two-point polarization norms retain
their usual bilinear convention. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.EqualPairR
open Real RoundFive Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22 (spinExternal spin_external)

def rotation(i j:Fin 6)(v:Six):Six:=fun k=>(if k=i then v j else 0)-(if k=j then v i else 0)
def form(i j:Fin 6)(u v:Six):ℂ:=u i*v j-u j*v i
lemma rotation_read(i j:Fin 6)(u v:Six):scalar u (rotation i j v)=form i j u v:=by
 unfold scalar rotation form
 simp_rw [mul_sub,sum_sub_distrib,mul_ite];simp

def vertex(p:ℕ)(i j:Fin 6)(u v:Six):ℂ:=(p:ℂ)*scalar u v^(p-1)*form i j u v
theorem actual_generator(p:ℕ)(i j:Fin 6)(u v:Six):
 HasDerivAt (fun t:ℂ=>(scalar u (v+t • rotation i j v))^p) (vertex p i j u v) 0:=by
 have E(t:ℂ):scalar u (v+t • rotation i j v)=scalar u v+t*form i j u v:=by
  rw [scalar_symm u _,VectorVertex.dot_add,scalar_symm v u,scalar_symm (rotation i j v) u,rotation_read]
 simp_rw [E]
 have H:HasDerivAt (fun t:ℂ=>scalar u v+t*form i j u v) (form i j u v) 0:=by
  convert (hasDerivAt_const (0:ℂ) (scalar u v)).add ((hasDerivAt_id (0:ℂ)).mul_const (form i j u v)) using 1 <;>simp <;>rfl
 convert H.pow p using 1
 simp [vertex]

def rAngular(n:ℕ)(a b c e:Six):ℂ:=
 ∑i:Fin 6,∑j:Fin 6,if i<j then vertex 2 i j a b*vertex (n+2) i j c e else 0

lemma antisym_pair(a b c e:Six):
 (∑i:Fin 6,∑j:Fin 6,if i<j then form i j a b*form i j c e else 0)=
 scalar a c*scalar b e-scalar a e*scalar b c:=by
 unfold scalar form
 norm_num [Fin.sum_univ_succ];ring

theorem actual_r_angular(n:ℕ)(a b c e:Six):
 rAngular n a b c e=2*((n:ℂ)+2)*scalar a b*scalar c e^(n+1)*
 (scalar a c*scalar b e-scalar a e*scalar b c):=by
 unfold rAngular
 have E(i j:Fin 6):(if i<j then vertex 2 i j a b*vertex (n+2) i j c e else 0)=
 (2*((n:ℂ)+2)*scalar a b*scalar c e^(n+1))*(if i<j then form i j a b*form i j c e else 0):=by
  by_cases h:i<j
  · simp [h,vertex,show n+2-1=n+1 by omega];push_cast;ring
  · simp [h]
 simp_rw [E,←Finset.mul_sum]
 rw [antisym_pair]

def physicalR(L G:ℝ)(n:ℕ)(a b c e:Six):ℂ:=
 ((spinExternal n/AdS5CFT4.Protected.KK.RVector.inverseCoupling L G:ℝ):ℂ)*rAngular n a b c e
theorem actual_physical_R(L G:ℝ)(N n:ℕ)(hN:0<N)
 (h:AdS5CFT4.Protected.KK.RVector.inverseCoupling L G=(N:ℝ)^2/(8*π^2))(a b c e:Six):
 physicalR L G n a b c e=
 ((((4*((n:ℝ)+1)*((n:ℝ)+2))/(π^2*(N:ℝ)^2)):ℝ):ℂ)*
 scalar a b*scalar c e^(n+1)*(scalar a c*scalar b e-scalar a e*scalar b c):=by
 unfold physicalR
 rw [spin_external,h,actual_r_angular]
 unfold AdS5CFT4.Protected.Witten.MixedExchange.charge
 push_cast
 have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 have Q:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 field_simp [P,Q] <;>ring
#print axioms actual_generator
#print axioms actual_r_angular
#print axioms actual_physical_R
end AdS5CFT4.Protected.MixedExchange.EqualPairR
