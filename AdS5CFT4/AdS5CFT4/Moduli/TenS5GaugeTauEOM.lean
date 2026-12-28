import AdS5CFT4.Moduli.TenS5SingletTauReduction
import AdS5CFT4.Moduli.TenS5GaugeScalarHarmonics
noncomputable section
namespace AdS5CFT4.Moduli.GaugeTauEOM
open Matrix Real Finset MeasureTheory
open AdS5CFT4.Gauge.KKNonAbelian
open SingletTau (External Angular scalarDot5 scalarDot10 shiftCoord pfield flux5 lap5)
open GaugeScalarHarmonics (pack hor inv_triangular_action adapted_action)
open scoped Matrix BigOperators
def frameGrad(g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)(p:External):Total→ℝ:=
    (warpedBlock g K Δ L C)⁻¹*ᵥpack p 0
lemma actual_frame_gradient(g K:BMat)(hg:g.det≠0){Δ L:ℝ}(hp:0<Δ)(hK:K.det=Δ)(lp:0<L)
    (C:Matrix T X ℝ)(p:External):
    frameGrad g K Δ L C p=pack ((sqrt Δ)⁻¹•(g⁻¹*ᵥp)) (-(C*ᵥ((sqrt Δ)⁻¹•(g⁻¹*ᵥp)))):=by
  unfold frameGrad
  rw [actual_warped_block_inverse g K hg hp hK lp C,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,inv_triangular_action]
  have H:hor C p 0=p:=by simp [hor]
  rw [H,adapted_action g K hg hp lp hK]
  simp only [Matrix.mulVec_zero,smul_zero]
  unfold triangularInverse triangular pack
  rw [Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec,Function.comp_def]
  funext i;cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,add_zero]
  have Q:(fun x:X=>(sqrt Δ)⁻¹*(g⁻¹*ᵥp) x)=(sqrt Δ)⁻¹•(g⁻¹*ᵥp):=by funext j; rw [Pi.smul_apply,smul_eq_mul]
  rw [Q]
/-- Ordinary chart A=E⁻¹ C with E the round coframe. Standard tensor
transformation of vertical contravariant current and density ρ=|det E|. -/
def chartA(E:BMat)(C:Matrix T X ℝ):Matrix T X ℝ:=E⁻¹*C
def fluxG(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
    (E:Angular→BMat)(ρ:Angular→ℝ)(C:External→Angular→Matrix T X ℝ)(L:ℝ)
    (f:External→ℝ)(x:External)(y:Angular)(i:Total):ℝ:=
    let v:=frameGrad (g x) (K x y) (Δ x y) L (C x y) (pfield f x)
    let d:=ρ y*sqrt |(warpedBlock (g x) (K x y) (Δ x y) L (C x y)).det|
    match i with | .inl μ=>d*v (.inl μ) | .inr a=>d*((E y)⁻¹*ᵥfun j=>v (.inr j)) a
theorem actual_flux_rows(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)
    (E:Angular→BMat)(ρ:Angular→ℝ)(C:External→Angular→Matrix T X ℝ){L:ℝ}(lp:0<L)
    (f:External→ℝ)(x:External)(y:Angular)(hg:(g x).det≠0)(hp:0<Δ x y)(hK:(K x y).det=Δ x y):
    (∀μ:X,fluxG g K Δ E ρ C L f x y (.inl μ)=ρ y*L^5*flux5 g f x μ) ∧
    (∀a:T,fluxG g K Δ E ρ C L f x y (.inr a)= -L^5*(∑μ:X,ρ y*chartA (E y) (C x y) a μ*flux5 g f x μ)):=by
  have V:=actual_frame_gradient (g x) (K x y) hg hp hK lp (C x y) (pfield f x)
  have W:=actual_warped_block_volume (g x) (K x y) hp hK lp (C x y)
  constructor
  · intro μ;unfold fluxG;dsimp only;rw [V,W]
    change ρ y*(L^5*sqrt (Δ x y)*sqrt |(g x).det|)*((sqrt (Δ x y))⁻¹*((g x)⁻¹*ᵥpfield f x) μ)=_
    unfold flux5 Matrix.mulVec dotProduct
    field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
  · intro a;unfold fluxG;dsimp only;rw [V,W]
    let B:External:=(g x)⁻¹*ᵥpfield f x
    let s:ℝ:=(sqrt (Δ x y))⁻¹
    change ρ y*(L^5*sqrt (Δ x y)*sqrt |(g x).det|)*(((E y)⁻¹*ᵥ(-(C x y*ᵥ(s•B)))) a)=_
    have Vc:(E y)⁻¹*ᵥ(-(C x y*ᵥ(s•B)))= -(s•(chartA (E y) (C x y)*ᵥB)):=by
      rw [Matrix.mulVec_neg,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec];rfl
    rw [Vc]
    have H:(∑μ:X,ρ y*chartA (E y) (C x y) a μ*flux5 g f x μ)=
        ρ y*sqrt |(g x).det| *((chartA (E y) (C x y))*ᵥB) a:=by
      have F5r(μ:X):flux5 g f x μ=sqrt |(g x).det| *B μ:=rfl
      simp_rw [F5r]
      change (∑μ:X,ρ y*chartA (E y) (C x y) a μ*(sqrt |(g x).det| *B μ))=ρ y*sqrt |(g x).det| *(∑μ:X,chartA (E y) (C x y) a μ*B μ)
      rw [mul_sum];apply sum_congr rfl;intro μ _;ring
    rw [H]
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    dsimp [s];field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
def densC(E:Angular→BMat)(ρ:Angular→ℝ)(C:External→Angular→Matrix T X ℝ)(x:External)(y:Angular)(a:T)(μ:X):ℝ:=ρ y*chartA (E y) (C x y) a μ
def dC(E:Angular→BMat)(ρ:Angular→ℝ)(C:External→Angular→Matrix T X ℝ)(x:External)(y:Angular)(a:T)(μ:X):ℝ:=deriv (fun t=>densC E ρ C x (shiftCoord y a t) a μ) 0
def lapG(g:External→BMat)(K:External→Angular→BMat)(Δ:External→Angular→ℝ)(E:Angular→BMat)(ρ:Angular→ℝ)
    (C:External→Angular→Matrix T X ℝ)(L:ℝ)(f:External→ℝ)(x:External)(y:Angular):ℝ:=
    ((∑μ:X,deriv (fun t=>fluxG g K Δ E ρ C L f (shiftCoord x μ t) y (.inl μ)) 0)+
     ∑a:T,deriv (fun t=>fluxG g K Δ E ρ C L f x (shiftCoord y a t) (.inr a)) 0)/
       (ρ y*sqrt |(warpedBlock (g x) (K x y) (Δ x y) L (C x y)).det|)
/-- Actual coordinate flux rows above supply these derivative identities. This
separate algebraic divergence binder avoids elaborating a duplicate large metric. -/
theorem gauged_divergence_read (ρ L δ d:ℝ)(hρ:0<ρ)(hL:0<L)(hδ:0<δ)(hd:0<d)
    (ext:X→ℝ)(vert:T→ℝ)(dA:T→X→ℝ)(q:X→ℝ)
    (hvert:∀ a,vert a= -L^5*(∑μ:X,dA a μ*q μ))
    (kill:∀ μ,∑a:T,dA a μ=0):
    ((∑μ:X,ρ*L^5*ext μ)+(∑a:T,vert a))/(ρ*(L^5*δ*d))=δ⁻¹*((∑μ:X,ext μ)/d):=by
  have J:(∑a:T,vert a)=0:=by
    simp_rw [hvert,←mul_sum];rw [sum_comm];simp_rw [←sum_mul,kill,zero_mul];simp
  rw [J,add_zero,←mul_sum]
  field_simp [hρ.ne',hL.ne',hδ.ne',hd.ne'] <;>ring
theorem actual_vertical_derivative (A:ℝ→T→X→ℝ)(q:X→ℝ)(L:ℝ)
    (smooth:∀ a μ,DifferentiableAt ℝ (fun t=>A t a μ) 0)(a:T):
    deriv (fun t=> -L^5*(∑μ:X,A t a μ*q μ)) 0=
       -L^5*(∑μ:X,deriv (fun t=>A t a μ) 0*q μ):=by
  exact ((HasDerivAt.fun_sum (u:=(univ:Finset X)) (fun μ _=>(smooth a μ).hasDerivAt.mul_const (q μ))).const_mul (-L^5)).deriv
/-- IIB nonlinear singlet scalar equations G3=0. -/
theorem actual_tau_rows(g K:BMat)(hg:g.det≠0){Δ L:ℝ}(hp:0<Δ)(hK:K.det=Δ)(lp:0<L)(C:Matrix T X ℝ)
    (φ lφ lχ:ℝ)(p q:External):
    (sqrt Δ)⁻¹*lφ-exp (2*φ)*scalarDot10 g K Δ L C q q=(sqrt Δ)⁻¹*(lφ-exp (2*φ)*scalarDot5 g q q) ∧
    (sqrt Δ)⁻¹*lχ+2*scalarDot10 g K Δ L C p q=(sqrt Δ)⁻¹*(lχ+2*scalarDot5 g p q):=by
  rw [SingletTau.true_singlet_dot g K hg hp hK lp C q q,SingletTau.true_singlet_dot g K hg hp hK lp C p q]
  constructor <;>ring
def stress5(φ:ℝ)(p q:External):BMat:=fun i j=>(p i*p j+exp (2*φ)*q i*q j)/2
lemma actual_tau_horizontal_source(φ:ℝ)(p q:External)(C:Matrix T X ℝ):
    (triangularInverse C)ᵀ*(Matrix.fromBlocks (stress5 φ p q) 0 0 0:TotalMat)*triangularInverse C=
    Matrix.fromBlocks (stress5 φ p q) 0 0 0:=by
  unfold triangularInverse triangular
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply];simp
#print axioms actual_frame_gradient
#print axioms actual_flux_rows
#print axioms gauged_divergence_read
#print axioms actual_vertical_derivative
#print axioms actual_tau_rows
#print axioms actual_tau_horizontal_source
end AdS5CFT4.Moduli.GaugeTauEOM
