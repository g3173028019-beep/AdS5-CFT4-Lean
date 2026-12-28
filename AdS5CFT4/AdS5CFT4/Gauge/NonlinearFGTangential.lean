import AdS5CFT4.Gauge.NonlinearFGRadialRicci
/-! Actual remaining tangential Christoffel components of the
same selected FG metric, with the intrinsic boundary-coordinate
connection retained. The radial part of R_ij is an identity
of actual coordinate rows, without dropping normal/tangential
mixed terms or assuming g and g' commute. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped BigOperators Topology
def Cz(z:ℝ)(G D:M):M:=(1/z)•G-(1/2:ℝ)•D
def Cder(z:ℝ)(G D DD:M):M:=(1/z)•D-(1/z^2)•G-(1/2:ℝ)•DD
def intrinsicGamma(A:M)(DX:I→M)(k i j:I):ℝ:=∑p:I,A k p/2*
  (DX i p j+DX j p i-DX p i j)
theorem actual_gamma_c {z:ℝ}(zp:0<z)(G A D:M)(DX:I→M)(i j:I):
    gamma z G A D DX none (some i) (some j)=Cz z G D i j:=by
  unfold gamma isum invBulk metricPartial radialBulk Cz
  simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [zp.ne'] <;>ring
theorem actual_gamma_intrinsic {z:ℝ}(zp:0<z)(G A D:M)(DX:I→M)(k i j:I):
    gamma z G A D DX (some k) (some i) (some j)=intrinsicGamma A DX k i j:=by
  unfold gamma isum invBulk metricPartial radialBulk intrinsicGamma
  simp only [zero_div,zero_mul,zero_add,add_zero,sub_zero]
  apply sum_congr rfl;intro p _
  field_simp [zp.ne'] <;>ring
theorem actual_Cder {z:ℝ}(zp:0<z){G D:ℝ→M}{DD:M}
    (gj:∀i j:I,HasDerivAt (fun t=>G t i j) (D z i j) z)
    (dj:∀i j:I,HasDerivAt (fun t=>D t i j) (DD i j) z)(i j:I):
    HasDerivAt (fun t=>Cz t (G t) (D t) i j) (Cder z (G z) (D z) DD i j) z:=by
  have V:HasDerivAt (fun t:ℝ=>1/t) (-1/z^2) z:=by
    apply ((hasDerivAt_const z (1:ℝ)).fun_div (hasDerivAt_id z) zp.ne').congr_deriv;simp
  unfold Cz Cder
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((V.mul (gj i j)).sub ((dj i j).const_mul (1/2))).congr_deriv (by ring)
/-- The actual intrinsic Ricci is supplied as Ric. The remaining
original radial rows are displayed explicitly. Derivative
∂_j Γ^z_{iz}=0; ∂_z Γ^z_{ij}=Cder; cross products from both
Γ^z_{ik} and Γ^k_{iz} retained. -/
def originalRicIJ(z:ℝ)(G A D DD Ric:M)(DX:I→M)(i j:I):ℝ:=
    Ric i j+Cder z G D DD i j+
    gamma z G A D DX none (some i) (some j)*
      isum (fun b=>gamma z G A D DX b none b)-
    ∑k:I,(gamma z G A D DX none (some j) (some k)*gamma z G A D DX (some k) (some i) none+
      gamma z G A D DX (some k) (some j) none*gamma z G A D DX none (some i) (some k))
theorem actual_RicIJ_rows {z:ℝ}(zp:0<z)(G A D DD Ric:M)(DX:I→M)
    (E:A*G=1)(sym:∀a b,G a b=G b a)(symD:∀a b,D a b=D b a)(symDX:∀p a b,DX p a b=DX p b a)(i j:I):
    originalRicIJ z G A D DD Ric DX i j=
      Ric i j+Cder z G D DD i j+Cz z G D i j*(-1/z+(Bz z A D).trace)-
       ((Cz z G D*Bz z A D) j i+(Cz z G D*Bz z A D) i j):=by
  obtain ⟨g0,g1,g2⟩:=actual_Grr z zp G A D DX
  have g3(i j:I):gamma z G A D DX (some i) none (some j)=Bz z A D i j:=
    actual_radial_gamma zp G A D DX E i j
  have g4(i j:I):gamma z G A D DX (some i) (some j) none=Bz z A D i j:=by
    rw [gamma_lower_symmetric z G A D DX _ _ _ sym symD symDX,g3]
  let C:M:=Cz z G D
  let B:M:=Bz z A D
  have c(i j:I):gamma z G A D DX none (some i) (some j)=C i j:=actual_gamma_c zp G A D DX i j
  have b(i j:I):gamma z G A D DX (some i) (some j) none=B i j:=g4 i j
  have b0(i j:I):gamma z G A D DX (some i) none (some j)=B i j:=g3 i j
  unfold originalRicIJ isum
  simp_rw [c,b,b0,g0]
  change _=Ric i j+Cder z G D DD i j+C i j*(-1/z+B.trace)-((C*B) j i+(C*B) i j)
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_add_distrib]
  rw [show (∑k:I,B k j*C i k)=(∑k:I,C i k*B k j) by apply sum_congr rfl;intro k _;ring]
theorem actual_CB_product (z:ℝ)(G A D:M)(E:G*A=1):
    Cz z G D*Bz z A D=(1/z)•D-(1/z^2)•G-(1/4:ℝ)•(D*A*D):=by
  unfold Cz Bz
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,
    ←mul_assoc,E,one_mul]
  have A: (1/z:ℝ)*(1/2)+1/2*(1/z)=1/z:=by ring
  have B:(1/z:ℝ)*(1/z)=1/z^2:=by ring
  rw [B,show (1/2:ℝ)*(1/2)=1/4 by ring]
  module
theorem actual_DAD_symmetric(A D:M)(as:∀i j,A i j=A j i)(ds:∀i j,D i j=D j i):
    ∀i j,(D*A*D) i j=(D*A*D) j i:=by
  intro i j
  have E:Dᵀ=D:=by ext i j;exact ds j i
  have F:Aᵀ=A:=by ext i j;exact as j i
  have H:(D*A*D)ᵀ=D*A*D:=by rw [Matrix.transpose_mul,Matrix.transpose_mul,E,F,mul_assoc]
  exact congrArg (fun M:M=>M j i) H
def tangentialExcess(z:ℝ)(G A D DD Ric:M):M:=
    Ric-(1/2:ℝ)•DD+(1/2:ℝ)•(D*A*D)-((A*D).trace/4)•D+
      (3/(2*z))•D+((A*D).trace/(2*z))•G
theorem actual_tangential_excess {z:ℝ}(zp:0<z)(G A D DD Ric:M)(DX:I→M)
    (E:A*G=1)(F:G*A=1)(sym:∀i j,G i j=G j i)(syA:∀i j,A i j=A j i)
    (symD:∀i j,D i j=D j i)(symDX:∀p i j,DX p i j=DX p j i)(i j:I):
    originalRicIJ z G A D DD Ric DX i j+4/z^2*G i j=tangentialExcess z G A D DD Ric i j:=by
  rw [actual_RicIJ_rows zp _ _ _ _ _ _ E sym symD symDX,actual_CB_product z _ _ _ F,trace_B]
  unfold Cder Cz tangentialExcess
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sym j i,symD j i,actual_DAD_symmetric A D syA symD j i]
  field_simp [zp.ne'] <;>ring
#print axioms actual_gamma_c
#print axioms actual_Cder
#print axioms actual_tangential_excess
end AdS5CFT4.Gauge.NonlinearFG
