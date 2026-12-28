import AdS5CFT4.Moduli.D3TwoCenterTidalTensor
/-! Exact orthonormalization of *all* actual Cartesian D3 Riemann
components, not just its Ricci contraction. The normalization
scales the original directional connection jets and quadratic terms.
No differentiability of independently fitted frame symbols is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real Ix Filter Finset
open scoped Topology BigOperators

def frameW(e:ℝ):Ix→ℝ
  | p _=>e
  | t _=>e⁻¹
def frameU(e:ℝ)(u:Der):Der:=fun a=>e⁻¹*u a
def frameD(e:ℝ)(D:Hess):Hess:=fun a b=>e⁻¹^2*D a b
def frameSign:Ix→ℝ
  | p i=>η i
  | t _=>1

theorem frameW_ne {e:ℝ}(en:e≠0)(k:Ix):frameW e k≠0:=by
  cases k <;>simp [frameW,en]

theorem normalized_metric(A:ℝ)(k i:Ix):
    frameW (exp A) k*frameW (exp A) i*metric A k i=
      if k=i then frameSign k else 0:=by
  have H:exp (-2*A)=(exp A)⁻¹^2:=by
    rw [show -2*A= -(A+A) by ring,exp_neg,exp_add,mul_inv_rev,pow_two]
  have J:exp (2*A)=exp A^2:=by rw [show 2*A=A+A by ring,exp_add,pow_two]
  cases k <;>cases i <;>simp [frameW,frameSign,metric,ηm,kd,H,J,Real.exp_neg]
  all_goals split_ifs <;>field_simp [(exp_pos A).ne']

theorem frame_Gamma(e:ℝ)(en:e≠0)(u:Der)(k i j:Ix):
    frameW e i*frameW e j/frameW e k*Γ (e⁻¹^4) u k i j=Γ 1 (frameU e u) k i j:=by
  cases k <;>cases i <;>cases j <;>simp [Γ,frameW,frameU] <;>field_simp [en] <;>ring

theorem frame_dGamma(e:ℝ)(en:e≠0)(u:Der)(D:Hess)(r k i j:Ix):
    frameW e r*frameW e i*frameW e j/frameW e k*dΓ (e⁻¹^4) u D r k i j=
      dΓ 1 (frameU e u) (frameD e D) r k i j:=by
  cases r <;>cases k <;>cases i <;>cases j <;>
    simp [dΓ,frameW,frameU,frameD] <;>field_simp [en] <;>ring

def rWeight(e:ℝ)(k i r s:Ix):ℝ:=frameW e i*frameW e r*frameW e s/frameW e k
def frameRiemann(A:D3Transverse→ℝ)(y:D3Transverse)(k i r s:Ix):ℝ:=
  frameSign k*rWeight (exp (A y)) k i r s*cartRiemann A y k i r s

def algebraRiemann(u:Der)(D:Hess)(k i r s:Ix):ℝ:=
  dΓ 1 u D r k i s-dΓ 1 u D s k i r+
    tot (fun l=>Γ 1 u k l r*Γ 1 u l i s)-
    tot (fun l=>Γ 1 u k l s*Γ 1 u l i r)

theorem rWeight_product(e:ℝ)(en:e≠0)(u:Der)(k l i r s:Ix):
    rWeight e k i r s*(Γ (e⁻¹^4) u k l r*Γ (e⁻¹^4) u l i s)=
      Γ 1 (frameU e u) k l r*Γ 1 (frameU e u) l i s:=by
  rw [←frame_Gamma e en u k l r,←frame_Gamma e en u l i s]
  unfold rWeight
  field_simp [frameW_ne en k,frameW_ne en l] <;>ring

theorem rWeight_tot(e:ℝ)(en:e≠0)(u:Der)(k i r s:Ix):
    rWeight e k i r s*tot (fun l=>Γ (e⁻¹^4) u k l r*Γ (e⁻¹^4) u l i s)=
      tot (fun l=>Γ 1 (frameU e u) k l r*Γ 1 (frameU e u) l i s):=by
  unfold tot
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  simp_rw [rWeight_product e en u]

theorem actual_all_frame_Riemann {A:D3Transverse→ℝ}{u:D3Transverse→Der}{y:D3Transverse}{D:Hess}
    (nA:∀ᶠ w in 𝓝 y,∀r,HasDerivAt (fun s:ℝ=>A (w+s•transverseAxis r)) (u w r) 0)
    (du:∀a r,HasDerivAt (fun s:ℝ=>u (y+s•transverseAxis r) a) (D a r) 0)(k i r s:Ix):
    frameRiemann A y k i r s=frameSign k*algebraRiemann (frameU (exp (A y)) (u y))
      (frameD (exp (A y)) D) k i r s:=by
  let e:=exp (A y)
  have ep:0<e:=exp_pos _
  have H:exp (-4*A y)=e⁻¹^4:=by
    rw [show -4*A y= -(4*A y) by ring,exp_neg]
    unfold e
    rw [inv_pow,←exp_natCast_mul]
    norm_num
  have D1:rWeight e k i r s*dΓ (e⁻¹^4) (u y) D r k i s=
      dΓ 1 (frameU e (u y)) (frameD e D) r k i s:=by
    rw [show rWeight e k i r s=frameW e r*frameW e i*frameW e s/frameW e k by unfold rWeight;ring,
      frame_dGamma e ep.ne']
  have D2:rWeight e k i r s*dΓ (e⁻¹^4) (u y) D s k i r=
      dΓ 1 (frameU e (u y)) (frameD e D) s k i r:=by
    rw [show rWeight e k i r s=frameW e s*frameW e i*frameW e r/frameW e k by unfold rWeight;ring,
      frame_dGamma e ep.ne']
  have P2:rWeight e k i r s*tot (fun l=>Γ (e⁻¹^4) (u y) k l s*Γ (e⁻¹^4) (u y) l i r)=
      tot (fun l=>Γ 1 (frameU e (u y)) k l s*Γ 1 (frameU e (u y)) l i r):=by
    rw [show rWeight e k i r s=rWeight e k i s r by unfold rWeight;ring,rWeight_tot e ep.ne']
  unfold frameRiemann cartRiemann algebraRiemann
  simp_rw [actual_connection_jet nA du,connection_components (Filter.Eventually.self_of_nhds nA),H]
  calc
    _=frameSign k*(rWeight e k i r s*dΓ (e⁻¹^4) (u y) D r k i s-
        rWeight e k i r s*dΓ (e⁻¹^4) (u y) D s k i r+
        rWeight e k i r s*tot (fun l=>Γ (e⁻¹^4) (u y) k l r*Γ (e⁻¹^4) (u y) l i s)-
        rWeight e k i r s*tot (fun l=>Γ (e⁻¹^4) (u y) k l s*Γ (e⁻¹^4) (u y) l i r)):=by
          unfold e;ring
    _=_:=by rw [D1,D2,rWeight_tot e ep.ne',P2]

#print axioms normalized_metric
#print axioms frame_Gamma
#print axioms frame_dGamma
#print axioms actual_all_frame_Riemann
end AdS5CFT4.Moduli.Warp
