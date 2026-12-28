import AdS5CFT4.Moduli.LLMPolarSymmetry
/-! True polar coordinate derivatives and literal pullback of
the Cartesian LLM metric. Rotational scalar symmetry and the
azimuthal source one-form are already derived by measured kernel
transport, rather than an assumption on the transformed metric. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Real Matrix Set MeasureTheory
open scoped Matrix
open HalfPlane (fieldX fieldY)

def polarUnit(θ:ℝ):Circle:=⟨⟨cos θ,sin θ⟩,by
  apply (show ‖(⟨cos θ,sin θ⟩:ℂ)‖=1→(⟨cos θ,sin θ⟩:ℂ)∈Submonoid.unitSphere ℂ by intro h;simpa [Submonoid.unitSphere] using h)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change cos θ*cos θ+sin θ*sin θ=1^2
  nlinarith [Real.sin_sq_add_cos_sq θ]⟩

def polarObserver(r θ:ℝ):ℂ:=rotation (polarUnit θ) (r:ℂ)
def dxJet(r θ dr dφ:ℝ):ℝ:=cos θ*dr-r*sin θ*dφ
def dyJet(r θ dr dφ:ℝ):ℝ:=sin θ*dr+r*cos θ*dφ

theorem real_polar_jet {r φ:ℝ→ℝ}{t dr dφ:ℝ}
    (hr:HasDerivAt r dr t)(hφ:HasDerivAt φ dφ t):
    HasDerivAt (fun s=>(polarObserver (r s) (φ s)).re) (dxJet (r t) (φ t) dr dφ) t:=by
  have H:=hr.mul hφ.cos
  convert H using 1
  · funext s;rw [polarObserver,rotation_apply]
    change ((⟨cos (φ s),sin (φ s)⟩:ℂ)*(r s:ℂ)).re=_
    simp [Complex.mul_re,mul_comm]
  · simp [dxJet];ring

theorem imag_polar_jet {r φ:ℝ→ℝ}{t dr dφ:ℝ}
    (hr:HasDerivAt r dr t)(hφ:HasDerivAt φ dφ t):
    HasDerivAt (fun s=>(polarObserver (r s) (φ s)).im) (dyJet (r t) (φ t) dr dφ) t:=by
  have H:=hr.mul hφ.sin
  convert H using 1
  · funext s;rw [polarObserver,rotation_apply]
    change ((⟨cos (φ s),sin (φ s)⟩:ℂ)*(r s:ℂ)).im=_
    simp [Complex.mul_im,mul_comm]
  · simp [dyJet];ring

theorem polar_euclidean(r θ dr dφ:ℝ):
    dxJet r θ dr dφ^2+dyJet r θ dr dφ^2=dr^2+r^2*dφ^2:=by
  unfold dxJet dyJet
  calc
    _=(sin θ^2+cos θ^2)*(dr^2+r^2*dφ^2):=by ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem polar_connection {D:Set ℂ}(dm:MeasurableSet D)(rad:radialColor D)(r θ dr dφ:ℝ){y:ℝ}(yp:0<y):
    fieldX D (polarObserver r θ) y*dxJet r θ dr dφ+
    fieldY D (polarObserver r θ) y*dyJet r θ dr dφ=dropletV D r y*dφ:=by
  obtain ⟨X,Y⟩:=rotated_connection dm rad (polarUnit θ) r yp
  rw [polarObserver,X,Y]
  change -(sin θ)*fieldY D (r:ℂ) y*dxJet r θ dr dφ+
    cos θ*fieldY D (r:ℂ) y*dyJet r θ dr dφ=_
  unfold dxJet dyJet dropletV
  calc
    _=(sin θ^2+cos θ^2)*(r*fieldY D (r:ℂ) y*dφ):=by ring
    _=_:=by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem actual_polar_pullback {D:Set ℂ}(dm:MeasurableSet D)(rad:radialColor D)
    (r θ dt dr dφ dh:ℝ){y:ℝ}(yp:0<y):
    let w:=polarObserver r θ
    let A:=hInv y (zfield D w y)
    let v:Fin 4→ℝ:=![dt,dxJet r θ dr dφ,dyJet r θ dr dφ,dh]
    dotProduct v (Causal.cartMetric A (fieldX D w y) (fieldY D w y) *ᵥ v)=
      dotProduct (Sum.elim ![dt,dφ] ![dr,dh]:BaseIx→ℝ)
        (baseMetric (dropletA D r y) r (dropletV D r y) *ᵥ Sum.elim ![dt,dφ] ![dr,dh]):=by
  dsimp only
  rw [Causal.actual_cart_norm,actual_base_pair]
  unfold Causal.shifted
  rw [show zfield D (polarObserver r θ) y=zfield D (r:ℂ) y from rotated_scalar dm rad (polarUnit θ) r y]
  rw [show dt+fieldX D (polarObserver r θ) y*dxJet r θ dr dφ+
      fieldY D (polarObserver r θ) y*dyJet r θ dr dφ=
      dt+dropletV D r y*dφ by rw [add_assoc,polar_connection dm rad r θ dr dφ yp]]
  rw [polar_euclidean]
  simp [tφ,φ,rTan,yTan,dropletA]
  ring

#print axioms real_polar_jet
#print axioms imag_polar_jet
#print axioms polar_connection
#print axioms actual_polar_pullback
end AdS5CFT4.Moduli.LLM.Wave
