import AdS5CFT4.Gauge.KKNonAbelianKoszul
/-! Actual horizontal Lie transport of the angular covectors in
the connection metric. On vertical fields U the original DY
returns U. The Lie derivative along H is H(U)−[H,U]=−BμU.
Consequently the derivative of a two-index skew source contracted
against DY∧DY is its true non-Abelian covariant derivative.
This supplies the electric D(*F) term of the IIB Bianchi slice.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def matPair(S:Mat)(u v:Vec):ℝ:=dot u (action S v)
def matrixBracket(A B:Mat):Mat:=A*B-B*A
def covPart(B S dS:Mat):Mat:=dS+matrixBracket B S

theorem actual_DY_Lie_vertical(B:Base→Conn)(U:VField)(x:Base)(y:Vec)(μ:X):
    Hfield B U x y μ-HVBracket B U x y μ= -action (B x μ) (U x y):=by
  rw [actual_HVBracket]
  abel

theorem matPair_add(S T:Mat)(u v:Vec):matPair (S+T) u v=matPair S u v+matPair T u v:=by
  unfold matPair
  rw [action_add]
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
theorem matPair_sub(S T:Mat)(u v:Vec):matPair (S-T) u v=matPair S u v-matPair T u v:=by
  unfold matPair
  rw [action_sub]
  simp [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem actual_covPart_pair(B S dS:Mat)(hb:skew B)(u v:Vec):
    matPair (covPart B S dS) u v=matPair dS u v-
      matPair S (action B u) v-matPair S u (action B v):=by
  unfold covPart matrixBracket
  rw [matPair_add,matPair_sub]
  unfold matPair
  rw [action_mul,action_mul,skew_pair B hb u (action S v)]
  ring

/-- Component derivative of the actual tensor contraction before
index transport, for any differentiable original family S(t)
and two differentiable vertical-component families. -/
theorem actual_pair_jet {S:ℝ→Mat}{u v:ℝ→Vec}{S0 dS:Mat}{u0 v0 du dv:Vec}{t:ℝ}
    (Hs:∀i j,HasDerivAt (fun z=>S z i j) (dS i j) t)
    (Hu:∀i,HasDerivAt (fun z=>u z i) (du i) t)
    (Hv:∀i,HasDerivAt (fun z=>v z i) (dv i) t)
    (hs:S t=S0)(hu:u t=u0)(hv:v t=v0):
    HasDerivAt (fun z=>matPair (S z) (u z) (v z))
      (matPair dS u0 v0+matPair S0 du v0+matPair S0 u0 dv) t:=by
  unfold matPair dot action Matrix.mulVec dotProduct
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=> (Hu i).fun_mul
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(Hs i j).fun_mul (Hv j))))
  apply J.congr_deriv
  simp only [hs,hu,hv]
  simp_rw [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  ring

theorem actual_transport_pair(B:Base→Conn)(U V:VField)(x:Base)(y:Vec)(μ:X)
    (S dS:Mat)(hb:skew (B x μ)):
    matPair dS (U x y) (V x y)+matPair S (Hfield B U x y μ-HVBracket B U x y μ) (V x y)+
      matPair S (U x y) (Hfield B V x y μ-HVBracket B V x y μ)=
      matPair (covPart (B x μ) S dS) (U x y) (V x y):=by
  rw [actual_DY_Lie_vertical,actual_DY_Lie_vertical,actual_covPart_pair _ _ _ hb]
  unfold matPair dot
  simp only [Pi.neg_apply,action,Matrix.mulVec, dotProduct,mul_neg,Finset.sum_neg_distrib,neg_mul]
  ring

def actualDStarF(B:Conn)(P:X→X→X→Mat)(DP:X→X→X→X→Mat)(μ ν ρ σ:X):Mat:=
    covPart (B μ) (P ν ρ σ) (DP μ ν ρ σ)-
    covPart (B ν) (P μ ρ σ) (DP ν μ ρ σ)+
    covPart (B ρ) (P μ ν σ) (DP ρ μ ν σ)-
    covPart (B σ) (P μ ν ρ) (DP σ μ ν ρ)

theorem actual_DStarF_pair(B:Conn)(P:X→X→X→Mat)(DP:X→X→X→X→Mat)(μ ν ρ σ:X)
    (hb:∀μ,skew (B μ))(u v:Vec):
    matPair (actualDStarF B P DP μ ν ρ σ) u v=
    (matPair (DP μ ν ρ σ) u v-matPair (P ν ρ σ) (action (B μ) u) v-matPair (P ν ρ σ) u (action (B μ) v))-
    (matPair (DP ν μ ρ σ) u v-matPair (P μ ρ σ) (action (B ν) u) v-matPair (P μ ρ σ) u (action (B ν) v))+
    (matPair (DP ρ μ ν σ) u v-matPair (P μ ν σ) (action (B ρ) u) v-matPair (P μ ν σ) u (action (B ρ) v))-
    (matPair (DP σ μ ν ρ) u v-matPair (P μ ν ρ) (action (B σ) u) v-matPair (P μ ν ρ) u (action (B σ) v)):=by
  unfold actualDStarF
  rw [matPair_sub,matPair_add,matPair_sub]
  simp_rw [actual_covPart_pair _ _ _ (hb _)]
#print axioms actual_DY_Lie_vertical
#print axioms actual_pair_jet
#print axioms actual_transport_pair
#print axioms actual_DStarF_pair
end AdS5CFT4.Gauge.KKNonAbelian
