import AdS5CFT4.Perturbative.QSCComplexLineSeeds

/-! The actual polynomial-parameter finite seeds
restrict to the previously established compact
analytic physical transfer family on each disk. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Metric

variable {T:LaurentLine}{k:ℕ}
variable (S:ComplexLineSeeds T k)(b ρ:ℝ)(ρ0:0<ρ)(ρ1:ρ≤1)
    (Safe:∀x:closedBall (0:ℂ) b,∀w:ℂ,‖w‖≤ρ→chartSafe T.g w)

abbrev lineData:= (T.family b).data ρ ρ0 ρ1 Safe

private theorem line_restrict_cont (i a:Fin 4):
    Continuous (fun q:closedBall (0:ℂ) b × ℂ=>((ComplexLineSeeds.at S q.1).colSeeds i).B q.2 a):=by
  change Continuous (fun q:closedBall (0:ℂ) b × ℂ=>((S i).seed (q.1:ℂ)).B q.2 a)
  let f:closedBall (0:ℂ) b × ℂ→ℂ × ℂ:=fun q=>(q.1,q.2)
  have C:Continuous f:=(continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  exact ((S i).joint a).comp C

def lineRestrictCol (i:Fin 4):FamilySeed (lineData (T:=T) b ρ ρ0 ρ1 Safe) i k where
  seed:=fun x=>(ComplexLineSeeds.at S x).colSeeds i
  joint:=fun a=>line_restrict_cont S b i a
  entire:=fun x a=>(S i).entire x a

def lineRestrict:FamilyMatrixSeed (lineData (T:=T) b ρ ρ0 ρ1 Safe) k :=
  ⟨lineRestrictCol S b ρ ρ0 ρ1 Safe⟩

theorem lineRestrict_at (x:closedBall (0:ℂ) b):
    (lineRestrict S b ρ ρ0 ρ1 Safe).at x=ComplexLineSeeds.at S x:=rfl

#print axioms lineRestrict_at
end AdS5CFT4.Perturbative.QSC.MixedQ
