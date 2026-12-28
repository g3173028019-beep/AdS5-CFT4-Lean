import AdS5CFT4.Moduli.LLMWaveTenVolume
/-! Literal four-base contribution to the scalar density divergence
in the stationary polar LLM chart, before Fourier separation.
The omitted common angular volume is independent of these four
coordinates; sphere derivatives are added separately. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Wave
open Matrix Real Finset Filter Set
open scoped Matrix BigOperators Topology

abbrev Field:=ℝ→ℝ→ℝ→ℝ→ℂ -- t,φ,r,y
abbrev Profile:=ℝ→ℝ→ℝ
abbrev Radial:=ℝ→ℝ→ℂ

def dt(F:Field)(t φ r y:ℝ):ℂ:=deriv (fun a=>F a φ r y) t
def dφ(F:Field)(t φ r y:ℝ):ℂ:=deriv (fun a=>F t a r y) φ
def dr(F:Field)(t φ r y:ℝ):ℂ:=deriv (fun a=>F t φ a y) r
def dy(F:Field)(t φ r y:ℝ):ℂ:=deriv (F t φ r) y

def gradient(F:Field)(t φ r y:ℝ):BaseIx→ℂ:=Sum.elim ![dt F t φ r y,dφ F t φ r y] ![dr F t φ r y,dy F t φ r y]
def weightedBase(A r y V:ℝ):BaseMat:=density A r y • baseInverse A r V

theorem weighted_base {A r:ℝ}(An:A≠0)(rn:r≠0)(y V:ℝ):
    weightedBase A r y V=fromBlocks (weightedTime A r y V) 0 0 (weightedRadial r y):=by
  ext i j
  cases i <;>cases j
  · simpa [weightedBase,baseInverse] using congrArg (fun M:Mat2=>M _ _) (weighted_time An rn y V)
  · simp [weightedBase,baseInverse]
  · simp [weightedBase,baseInverse]
  · simpa [weightedBase,baseInverse] using congrArg (fun M:Mat2=>M _ _) (weighted_radial An r y)

def flux(A V:Profile)(F:Field)(t φ r y:ℝ):BaseIx→ℂ:=
    (weightedBase (A r y) r y (V r y)).map Complex.ofReal *ᵥ gradient F t φ r y

def timeCoeff(A V:Profile)(r y:ℝ):ℝ:=r*y^3*((V r y)^2/r^2-1/(A r y)^2)
def mixedCoeff(V:Profile)(r y:ℝ):ℝ:= -y^3*V r y/r
def azimuthCoeff(r y:ℝ):ℝ:=y^3/r
def spaceCoeff(r y:ℝ):ℝ:=r*y^3

theorem flux_entries(A V:Profile)(F:Field)(t φ r y:ℝ)(An:A r y≠0)(rn:r≠0):
    flux A V F t φ r y=Sum.elim
      ![(timeCoeff A V r y:ℂ)*dt F t φ r y+(mixedCoeff V r y:ℂ)*dφ F t φ r y,
        (mixedCoeff V r y:ℂ)*dt F t φ r y+(azimuthCoeff r y:ℂ)*dφ F t φ r y]
      ![(spaceCoeff r y:ℂ)*dr F t φ r y,(spaceCoeff r y:ℂ)*dy F t φ r y]:=by
  funext i
  rw [flux,weighted_base An rn]
  cases i with
  | inl i=>
    fin_cases i <;>simp [Matrix.mulVec,dotProduct,gradient,Fintype.sum_sum_type,Fin.sum_univ_two,
      weightedTime,weightedRadial,timeCoeff,mixedCoeff,azimuthCoeff,spaceCoeff]
  | inr i=>
    fin_cases i <;>simp [Matrix.mulVec,dotProduct,gradient,Fintype.sum_sum_type,Fin.sum_univ_two,
      weightedTime,weightedRadial,timeCoeff,mixedCoeff,azimuthCoeff,spaceCoeff]

def baseDiv(A V:Profile)(F:Field)(t φ r y:ℝ):ℂ:=
  deriv (fun s=>flux A V F s φ r y (Sum.inl 0)) t+
  deriv (fun s=>flux A V F t s r y (Sum.inl 1)) φ+
  deriv (fun s=>flux A V F t φ s y (Sum.inr 0)) r+
  deriv (fun s=>flux A V F t φ r s (Sum.inr 1)) y

def explicitDiv(A V:Profile)(F:Field)(t φ r y:ℝ):ℂ:=
  deriv (fun s=>(timeCoeff A V r y:ℂ)*dt F s φ r y+(mixedCoeff V r y:ℂ)*dφ F s φ r y) t+
  deriv (fun s=>(mixedCoeff V r y:ℂ)*dt F t s r y+(azimuthCoeff r y:ℂ)*dφ F t s r y) φ+
  deriv (fun s=>(spaceCoeff s y:ℂ)*dr F t φ s y) r+
  deriv (fun s=>(spaceCoeff r s:ℂ)*dy F t φ r s) y

theorem actual_divergence(A V:Profile)(F:Field)(t φ r y:ℝ)(An:∀r y,0<r→0<y→A r y≠0)
    (rp:0<r)(yp:0<y):baseDiv A V F t φ r y=explicitDiv A V F t φ r y:=by
  unfold baseDiv explicitDiv
  have T:(fun s=>flux A V F s φ r y (Sum.inl 0))=
      fun s=>(timeCoeff A V r y:ℂ)*dt F s φ r y+(mixedCoeff V r y:ℂ)*dφ F s φ r y:=by
    funext s;rw [flux_entries A V F s φ r y (An r y rp yp) rp.ne'];rfl
  have P:(fun s=>flux A V F t s r y (Sum.inl 1))=
      fun s=>(mixedCoeff V r y:ℂ)*dt F t s r y+(azimuthCoeff r y:ℂ)*dφ F t s r y:=by
    funext s;rw [flux_entries A V F t s r y (An r y rp yp) rp.ne'];rfl
  have R:(fun s=>flux A V F t φ s y (Sum.inr 0))=ᶠ[𝓝 r]
      fun s=>(spaceCoeff s y:ℂ)*dr F t φ s y:=by
    filter_upwards [Ioi_mem_nhds rp] with s sp
    rw [flux_entries A V F t φ s y (An s y sp yp) (show 0<s from sp).ne'];rfl
  have Y:(fun s=>flux A V F t φ r s (Sum.inr 1))=ᶠ[𝓝 y]
      fun s=>(spaceCoeff r s:ℂ)*dy F t φ r s:=by
    filter_upwards [Ioi_mem_nhds yp] with s sp
    rw [flux_entries A V F t φ r s (An r s rp sp) rp.ne'];rfl
  rw [T,P,R.deriv_eq,Y.deriv_eq]

#print axioms flux_entries
#print axioms actual_divergence
end AdS5CFT4.Moduli.LLM.Wave
