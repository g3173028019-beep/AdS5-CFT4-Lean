import AdS5CFT4.Moduli.LLMWaveFluxFactor
/-! Genuine ten-coordinate scalar divergence and its separated
decomposition; all derivatives act on the actual density flux.
The positive-r/y domain is open, so radial and height derivatives
only use the physical point's local neighborhood. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Finset Filter Set
open scoped Matrix BigOperators Topology

def fullDiv(A V P M:Profile)(C D:AngularChart)(F:FullField)(t φ r y:ℝ)(p q:Point3):ℂ:=
  deriv (fun s=>fullFlux A V P M C D F s φ r y p q (.inl (.inl 0))) t+
  deriv (fun s=>fullFlux A V P M C D F t s r y p q (.inl (.inl 1))) φ+
  deriv (fun s=>fullFlux A V P M C D F t φ s y p q (.inl (.inr 0))) r+
  deriv (fun s=>fullFlux A V P M C D F t φ r s p q (.inl (.inr 1))) y+
  (∑i:Fin 3,deriv (fun s=>fullFlux A V P M C D F t φ r y (Function.update p i s) q (.inr (.inl i))) (p i))+
  (∑i:Fin 3,deriv (fun s=>fullFlux A V P M C D F t φ r y p (Function.update q i s) (.inr (.inr i))) (q i))

def angFactor(C D:AngularChart)(Y Z:AngularField)(p q:Point3):ℂ:=
  (angularVolume (C.G p) (D.G q):ℂ)*(Y p*Z q)

theorem factor_full_div(A V P M:Profile)(C D:AngularChart)(F:Field)(Y Z:AngularField)
    (t φ r y:ℝ)(p q:Point3)(rp:0<r)(yp:0<y)
    (ap:∀r y,0<r→0<y→0<A r y)(pm:∀r y,0<r→0<y→P r y*M r y=y^2)
    (hF:∀t φ r y,0<r→0<y→BaseDifferentiable F t φ r y)
    (hY:∀p j,DifferentiableAt ℝ (fun s=>Y (Function.update p j s)) (p j))
    (hZ:∀q j,DifferentiableAt ℝ (fun s=>Z (Function.update q j s)) (q j)):
    fullDiv A V P M C D (factorField F Y Z) t φ r y p q=
      angFactor C D Y Z p q*baseDiv A V F t φ r y+
      ((density (A r y) r y/(P r y)*chartDensity D q:ℝ):ℂ)*(F t φ r y*Z q)*angularDiv C Y p+
      ((density (A r y) r y/(M r y)*chartDensity C p:ℝ):ℂ)*(F t φ r y*Y p)*angularDiv D Z q:=by
  have T:(fun s=>fullFlux A V P M C D (factorField F Y Z) s φ r y p q (.inl (.inl 0)))=
      (fun s=>angFactor C D Y Z p q*flux A V F s φ r y (.inl 0)):=by
    funext s
    exact factor_flux_base A V P M C D F Y Z s φ r y p q rp yp (ap r y rp yp) (pm r y rp yp) (hF s φ r y rp yp) _
  have X:(fun s=>fullFlux A V P M C D (factorField F Y Z) t s r y p q (.inl (.inl 1)))=
      (fun s=>angFactor C D Y Z p q*flux A V F t s r y (.inl 1)):=by
    funext s
    exact factor_flux_base A V P M C D F Y Z t s r y p q rp yp (ap r y rp yp) (pm r y rp yp) (hF t s r y rp yp) _
  have R:(fun s=>fullFlux A V P M C D (factorField F Y Z) t φ s y p q (.inl (.inr 0)))=ᶠ[𝓝 r]
      (fun s=>angFactor C D Y Z p q*flux A V F t φ s y (.inr 0)):=by
    filter_upwards [Ioi_mem_nhds rp] with s sp
    exact factor_flux_base A V P M C D F Y Z t φ s y p q sp yp (ap s y sp yp) (pm s y sp yp) (hF t φ s y sp yp) _
  have H:(fun s=>fullFlux A V P M C D (factorField F Y Z) t φ r s p q (.inl (.inr 1)))=ᶠ[𝓝 y]
      (fun s=>angFactor C D Y Z p q*flux A V F t φ r s (.inr 1)):=by
    filter_upwards [Ioi_mem_nhds yp] with s sp
    exact factor_flux_base A V P M C D F Y Z t φ r s p q rp sp (ap r s rp sp) (pm r s rp sp) (hF t φ r s rp sp) _
  have AP(i:Fin 3):(fun s=>fullFlux A V P M C D (factorField F Y Z) t φ r y (Function.update p i s) q (.inr (.inl i)))=
      (fun s=>((density (A r y) r y/(P r y)*chartDensity D q:ℝ):ℂ)*(F t φ r y*Z q)*
        angularFlux C Y (Function.update p i s) i):=by
    funext s
    exact factor_flux_plus A V P M C D F Y Z t φ r y _ q rp yp (ap r y rp yp) (pm r y rp yp) (hY _) i
  have AM(i:Fin 3):(fun s=>fullFlux A V P M C D (factorField F Y Z) t φ r y p (Function.update q i s) (.inr (.inr i)))=
      (fun s=>((density (A r y) r y/(M r y)*chartDensity C p:ℝ):ℂ)*(F t φ r y*Y p)*
        angularFlux D Z (Function.update q i s) i):=by
    funext s
    exact factor_flux_minus A V P M C D F Y Z t φ r y p _ rp yp (ap r y rp yp) (pm r y rp yp) (hZ _) i
  rw [fullDiv,T,X,R.deriv_eq,H.deriv_eq]
  simp only [deriv_const_mul_field, AP,AM]
  unfold baseDiv angularDiv
  rw [Finset.mul_sum,Finset.mul_sum]
  ring

#print axioms factor_full_div
end AdS5CFT4.Moduli.LLM.Wave
