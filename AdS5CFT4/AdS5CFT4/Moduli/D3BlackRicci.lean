import AdS5CFT4.Moduli.D3BlackConnection

/-! The genuine local Ricci tensor is computed by differentiating the
Christoffel symbols, before restricting F to a blackening polynomial. -/
noncomputable section
namespace AdS5CFT4.Moduli.Black
open Filter Set Ix
open scoped Topology BigOperators

def symbolsJet (L u f df ddf : ℝ) : Ix → Ix → Ix → ℝ
  | v,v,v => ddf/2
  | r,v,v => (df^2+f*ddf)/2
  | r,v,r | r,r,v => -ddf/2
  | v,x i,x j => if i=j then -1/L^2 else 0
  | r,x i,x j => if i=j then -(df*u+f)/L^2 else 0
  | x i,r,x j | x i,x j,r => if i=j then -1/u^2 else 0
  | _,_,_ => 0

theorem actual_symbols_jet {F D : ℝ→ℝ} {u DD : ℝ} (L : ℝ) (hu : 0<u)
    (hf : HasDerivAt F (D u) u) (hd : HasDerivAt D DD u) (k a b : Ix) :
    HasDerivAt (fun t ↦ symbols L t (F t) (D t) k a b)
      (symbolsJet L u (F u) (D u) DD k a b) u := by
  have dF := ((hf.mul hd).div_const 2)
  have dm := ((hf.neg.mul (hasDerivAt_id u)).div_const (L^2))
  have di := (hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id u) hu.ne'
  have dF' : HasDerivAt (fun t ↦ F t*D t/2) (((D u)^2+F u*DD)/2) u := by
    apply dF.congr_deriv; ring
  have dm' : HasDerivAt (fun t ↦ -F t*t/L^2) (-(D u*u+F u)/L^2) u := by
    apply dm.congr_deriv; simp; ring
  have di' : HasDerivAt (fun t : ℝ ↦ 1/t) (-1/u^2) u := by
    apply di.congr_deriv; simp
  cases k <;> cases a <;> cases b <;> simp only [symbols,symbolsJet]
  all_goals try split_ifs
  all_goals first
    | exact (hasDerivAt_const _ _)
    | exact hd.div_const 2
    | exact hd.neg.div_const 2
    | exact (hasDerivAt_id u).neg.div_const (L^2)
    | exact dF'
    | exact dm'
    | exact di'

theorem coordinate_connection_deriv {F D : ℝ→ℝ} {u DD L : ℝ} (hL : 0<L) (hu : 0<u)
    (hf : ∀ t>0, HasDerivAt F (D t) t) (hd : HasDerivAt D DD u) (k a b : Ix) :
    deriv (fun t ↦ christoffel L F t k a b) u = symbolsJet L u (F u) (D u) DD k a b := by
  have eq : (fun t ↦ christoffel L F t k a b) =ᶠ[𝓝 u] (fun t ↦ symbols L t (F t) (D t) k a b) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact christoffel_components hL ht (hf _ ht) k a b
  rw [eq.deriv_eq,(actual_symbols_jet L hu (hf _ hu) hd k a b).deriv]

def ricci (L : ℝ) (F : ℝ→ℝ) (u : ℝ) (a b : Ix) : ℝ := sum5 (fun k ↦
  coordPartial k (fun t ↦ christoffel L F t k a b) u -
  coordPartial b (fun t ↦ christoffel L F t k a k) u +
  sum5 (fun l ↦ christoffel L F u k k l * christoffel L F u l a b -
    christoffel L F u k b l * christoffel L F u l a k))

def ricciComp (L u f df DD : ℝ) : Ix→Ix→ℝ
  | v,v => f*(DD+3*df/u)/2
  | r,v | v,r => -(DD+3*df/u)/2
  | x i,x j => if i=j then -(u*df+2*f)/L^2 else 0
  | _,_ => 0

/-- The Ricci tensor has 25 components (three transverse spatial
directions); this symbolic contraction does not inherit the dimension
of the 4/3 black brane. -/
theorem genuine_ricci {F D : ℝ→ℝ} {u DD L : ℝ} (hL : 0<L) (hu : 0<u)
    (hf : ∀ t>0, HasDerivAt F (D t) t) (hd : HasDerivAt D DD u) (a b : Ix) :
    ricci L F u a b = ricciComp L u (F u) (D u) DD a b := by
  unfold ricci coordPartial
  simp only [coordinate_connection_deriv hL hu hf hd,
    christoffel_components hL hu (hf _ hu)]
  cases a <;> cases b <;> simp [sum5,ricciComp,symbols,symbolsJet,ite_mul,mul_ite,ite_div]
  all_goals repeat' split_ifs
  all_goals try simp_all
  all_goals field_simp [hu.ne',hL.ne'] <;> ring

#print axioms genuine_ricci
end AdS5CFT4.Moduli.Black
