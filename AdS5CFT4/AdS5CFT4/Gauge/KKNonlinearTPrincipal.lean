import AdS5CFT4.Gauge.KKNonlinearTInverse
import AdS5CFT4.Gauge.IIBLinearConnection
/-! Genuine principal (second-coordinate-jet) external Einstein
curvature coefficient in the arbitrary non-diagonal scalar
uplift. Holding metric and first jets fixed, original Ricci
is affine in the second metric jets. Exact full contraction
with the measured exterior inverse block yields Δ^{-1/2}
times the original five-dimensional principal scalar. This is
not a claim that warp-gradient and scalar kinetic terms vanish.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open AdS5CFT4.Gauge.IIBLinear (ricciJet gammaPart gammaVariation low)
open scoped BigOperators

section Generic
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Mι (ι:Type*):=Matrix ι ι ℝ
abbrev Dι (ι:Type*):=ι→Mι ι
abbrev Eι (ι:Type*):=ι→ι→Mι ι

def principal(ginv:Mι ι)(E:Eι ι):ℝ:=
    ∑i:ι,∑j:ι,∑k:ι,∑l:ι,ginv i j*ginv k l*(low (E k) l i j-low (E j) l i k)
def scalarRicci(G:Mι ι)(D:Dι ι)(E:Eι ι):ℝ:=∑i:ι,∑j:ι,G⁻¹ i j*ricciJet G D E i j

theorem low_add(D E:Dι ι)(l i j:ι):low (fun a=>D a+E a) l i j=low D l i j+low E l i j:=by
  unfold low
  simp only [Matrix.add_apply]
  ring

theorem gammaPart_add_second(G:Mι ι)(D:Dι ι)(E F:Eι ι)(a k i j:ι):
    gammaPart G D (fun a b=>E a b+F a b) a k i j=
      gammaPart G D E a k i j+∑l:ι,G⁻¹ k l*low (F a) l i j:=by
  unfold gammaPart gammaVariation
  simp_rw [low_add,mul_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem actual_Ricci_second_affine(G:Mι ι)(D:Dι ι)(E F:Eι ι)(i j:ι):
    ricciJet G D (fun a b=>E a b+F a b) i j=ricciJet G D E i j+
      ∑k:ι,∑l:ι,G⁻¹ k l*(low (F k) l i j-low (F j) l i k):=by
  have J(k:ι):gammaPart G D (fun a b=>E a b+F a b) k k i j-
      gammaPart G D (fun a b=>E a b+F a b) j k i k=
      (gammaPart G D E k k i j-gammaPart G D E j k i k)+
        ∑l:ι,G⁻¹ k l*(low (F k) l i j-low (F j) l i k):=by
    rw [gammaPart_add_second,gammaPart_add_second]
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  unfold ricciJet
  simp_rw [J,Finset.sum_add_distrib]
  ring

theorem actual_scalar_principal(G:Mι ι)(D:Dι ι)(E F:Eι ι):
    scalarRicci G D (fun a b=>E a b+F a b)-scalarRicci G D E=principal G⁻¹ F:=by
  unfold scalarRicci principal
  simp_rw [actual_Ricci_second_affine,mul_add,Finset.sum_add_distrib]
  have H:(∑i:ι,∑j:ι,G⁻¹ i j*(∑k:ι,∑l:ι,G⁻¹ k l*
      (low (F k) l i j-low (F j) l i k)))=
      ∑i:ι,∑j:ι,∑k:ι,∑l:ι,G⁻¹ i j*G⁻¹ k l*(low (F k) l i j-low (F j) l i k):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [H]
  ring
end Generic

abbrev ExtSecond:=X→X→BMat
def embedHess(c:ℝ)(E:ExtSecond)(a b:Total):TotalMat:=fun k l=>
    match a,b,k,l with
    | .inl μ,.inl ν,.inl ρ,.inl σ=>c*E μ ν ρ σ
    | _,_,_,_=>0
def embedLow(c:ℝ)(E:ExtSecond)(a k i j:Total):ℝ:=
    match a,k,i,j with
    | .inl μ,.inl ν,.inl ρ,.inl σ=>c*low (E μ) ν ρ σ
    | _,_,_,_=>0

theorem actual_embedLow(c:ℝ)(E:ExtSecond)(a k i j:Total):
    low (embedHess c E a) k i j=embedLow c E a k i j:=by
  cases a <;> cases k <;> cases i <;> cases j <;>
    simp [low,embedHess,embedLow] <;>ring

theorem actual_scaled_principal(ginv:BMat)(Ginv:TotalMat){c:ℝ}(h:c≠0)(he:∀μ ν:X,
    Ginv (.inl μ) (.inl ν)=c⁻¹*ginv μ ν)(E:ExtSecond):
    principal Ginv (embedHess c E)=c⁻¹*principal ginv E:=by
  unfold principal
  simp_rw [actual_embedLow]
  simp only [Fintype.sum_sum_type,embedLow,mul_zero,sub_self,Finset.sum_const_zero,add_zero,zero_add,he]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  field_simp [h]
  <;>ring

theorem actual_warped_external_scalar(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(C:Matrix T X ℝ)
    (D:Dι Total)(E:Eι Total)(F:ExtSecond):
    let G:=warpedBlock g K Δ L C
    scalarRicci G D (fun a b=>E a b+embedHess (sqrt Δ) F a b)-scalarRicci G D E=
      (sqrt Δ)⁻¹*principal g⁻¹ F:=by
  dsimp
  rw [actual_scalar_principal,actual_scaled_principal _ _ (sqrt_ne_zero'.mpr hΔ)
    (fun μ ν=>actual_external_inverse_block g K hg hΔ hK hL C μ ν)]

theorem actual_EH_principal_warp_cancel(g K:BMat)(hg:g.det≠0){Δ:ℝ}(hΔ:0<Δ)(hK:K.det=Δ)
    {L:ℝ}(hL:0<L)(C:Matrix T X ℝ)
    (D:Dι Total)(E:Eι Total)(F:ExtSecond):
    let G:=warpedBlock g K Δ L C
    sqrt |G.det| *(scalarRicci G D (fun a b=>E a b+embedHess (sqrt Δ) F a b)-scalarRicci G D E)=
      L^5*sqrt |g.det| *principal g⁻¹ F:=by
  dsimp
  rw [actual_warped_external_scalar g K hg hΔ hK hL C D E F,
    actual_warped_block_volume g K hΔ hK hL C]
  field_simp [sqrt_ne_zero'.mpr hΔ]
  <;>ring
#print axioms actual_scalar_principal
#print axioms actual_scaled_principal
#print axioms actual_EH_principal_warp_cancel
end AdS5CFT4.Gauge.KKNonAbelian
