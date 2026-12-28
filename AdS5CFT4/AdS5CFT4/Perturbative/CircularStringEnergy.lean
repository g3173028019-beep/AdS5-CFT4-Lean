import AdS5CFT4.Perturbative.CircularStringGeometry
import AdS5CFT4.Perturbative.PenroseJacobian

/-! # Actual Noether charges and the equal-spin circular-string dispersion

The global time charge is the negative target-space metric pairing, and each
rotation is integrated Xₐ ∂τX_b − X_b ∂τXₐ. With dimensionless tension
√λ/(2π), the same Virasoro constraint gives E² = J² + λm², J₁=J₂=J/2.
This checks a classical solution; it asserts neither stability nor a finite-J
string spectrum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularString
open Real Penrose Filter
open scoped Interval Topology

theorem center_time_motion (κ t : ℝ) : HasAmbVel (center κ) (centerV κ t 1) t := by
  have h : HasDerivAt (fun x : ℝ=>κ*x) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have c := h.cos
  have s := h.sin
  constructor
  · simpa [center,centerV,sixAmb,mul_comm] using c
  · simpa [center,centerV,sixAmb,mul_comm] using c
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [center,centerV,sixAmb,mul_comm] using s
    · simp [center,centerV,sixAmb,Fin.tail,hasDerivAt_const]

/-- Both time-plane coordinates have ambient acceleration normal to the AdS
quadric. The other four components are zero; no transverse force is dropped. -/
theorem center_geodesic (κ t : ℝ) :
    HasAmbVel (fun s=>centerV κ s 1)
      (sixAmb (-κ^2*cos (κ*t)) (-κ^2*sin (κ*t)) 0) t := by
  have h : HasDerivAt (fun x : ℝ=>κ*x) κ t := by simpa using (hasDerivAt_id t).const_mul κ
  have s := h.sin.const_mul (-κ)
  have c := h.cos.const_mul κ
  constructor
  · convert s using 1 <;> simp [centerV,sixAmb] <;> ring
  · convert s using 1 <;> simp [centerV,sixAmb] <;> ring
  · intro i;refine Fin.cases ?_ (fun j=>?_) i
    · convert c using 1 <;> simp [centerV,sixAmb] <;> ring
    · simp [centerV,sixAmb,Fin.tail,hasDerivAt_const]

def timeK (κ t : ℝ) := sixAmb (-sin (κ*t)) (cos (κ*t)) 0
def timeDensity (κ t : ℝ) := -amb (centerV κ t 1) (timeK κ t)
def densityJ (i j : Fin 4) (ω m t s : ℝ) :=
  X ω m t s i*V ω m t s 1 0 j-X ω m t s j*V ω m t s 1 0 i

theorem densities (κ ω m t s : ℝ) :
    timeDensity κ t=κ ∧ densityJ 0 1 ω m t s=ω/2 ∧ densityJ 2 3 ω m t s=ω/2 := by
  constructor
  · simp [timeDensity,timeK,centerV,sixAmb_pair,d4]
    linear_combination κ*(Real.sin_sq_add_cos_sq (κ*t))
  · constructor
    · simp [densityJ,X,V,alpha,beta,inPlane,wave,angle]
      calc
        _=ω*rad^2 := by linear_combination ω*rad^2*(Real.sin_sq_add_cos_sq (ω*t+m*s))
        _=_ := by rw [rad_sq];ring
    · simp [densityJ,X,V,alpha,beta,inPlane,wave,angle]
      calc
        _=ω*rad^2 := by linear_combination ω*rad^2*(Real.sin_sq_add_cos_sq (ω*t-m*s))
        _=_ := by rw [rad_sq];ring

def Echarge (T κ t : ℝ) := (T/(2*π))*(∫ _s in (0:ℝ)..2*π,timeDensity κ t)
def Jcharge (i j : Fin 4) (T ω m t : ℝ) :=
  (T/(2*π))*(∫ s in (0:ℝ)..2*π,densityJ i j ω m t s)
def Jtotal (T ω m t : ℝ) := Jcharge 0 1 T ω m t+Jcharge 2 3 T ω m t

theorem integrated (T κ ω m t : ℝ) :
    Echarge T κ t=T*κ ∧ Jcharge 0 1 T ω m t=T*ω/2 ∧ Jcharge 2 3 T ω m t=T*ω/2 := by
  have c : timeDensity κ t=κ := (densities κ ω m t 0).1
  have a (s : ℝ) : densityJ 0 1 ω m t s=ω/2:=(densities κ ω m t s).2.1
  have b (s : ℝ) : densityJ 2 3 ω m t s=ω/2:=(densities κ ω m t s).2.2
  refine ⟨?_,?_,?_⟩ <;> simp [Echarge,Jcharge,c,a,b,smul_eq_mul] <;> field_simp [Real.pi_ne_zero] <;> ring

theorem string_dispersion {T κ ω m t : ℝ} (h : pullback κ ω m t 0 1 0 1 0+
    pullback κ ω m t 0 0 1 0 1=0) :
    (Echarge T κ t)^2=(Jtotal T ω m t)^2+T^2*m^2 := by
  have e:=(virasoro κ ω m t 0).2.mp h
  obtain ⟨K,U,V⟩:=integrated T κ ω m t
  rw [K,Jtotal,U,V]
  linear_combination T^2*e

theorem fast_spin_energy {T E J m : ℝ} (hJ : 0<J) (hE : 0≤E) (eq : E^2=J^2+T^2*m^2) :
    E-J = (T^2/J)*m^2/(1+Real.sqrt (1+(T/J)^2*m^2)) := by
  have q : 0≤1+(T/J)^2*m^2 := by positivity
  have h : Real.sqrt (1+(T/J)^2*m^2)=E/J := by
    rw [←Real.sqrt_sq (div_nonneg hE hJ.le)]
    congr 1
    field_simp
    linear_combination -eq
  rw [h]
  have z : 1+E/J≠0 := by positivity
  field_simp [z,hJ.ne',show J+E≠0 by positivity]
  nlinarith

end AdS5CFT4.Perturbative.CircularString
#print axioms AdS5CFT4.Perturbative.CircularString.string_dispersion
#print axioms AdS5CFT4.Perturbative.CircularString.fast_spin_energy
