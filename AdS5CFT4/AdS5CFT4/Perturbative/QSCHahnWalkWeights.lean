import AdS5CFT4.Perturbative.QSCHahnWalkCount

/-! Uniform bulk approximation for every fixed-length walk of the
actual finite-spin scaled Jacobi matrix. The previously verified
β_j-(j+1)²/16 bound controls each downward edge. Actual weights
and reference weights lie between zero and one, so the error is
additive over steps, including all walk choices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Real Finset

def gridWeight(S i:ℕ):ℝ:=(i:ℝ)^2/(16*(S:ℝ)^2)
def refEdge(S i:ℕ)(b:Bool):ℝ:=if b then 1 else gridWeight S i

theorem gridWeight_bounds(S i:ℕ)(S0:2≤S)(I:i<S):0≤gridWeight S i∧gridWeight S i≤1:=by
  refine ⟨by unfold gridWeight;positivity,?_⟩
  have Sr:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
  have Ir:(i:ℝ)≤(S:ℝ):=by exact_mod_cast I.le
  unfold gridWeight
  apply (div_le_iff₀ (by positivity : 0<16*(S:ℝ)^2)).mpr
  nlinarith [sq_nonneg (S:ℝ),mul_nonneg (sub_nonneg.mpr Ir) (show 0≤(S:ℝ)+(i:ℝ) by positivity)]

theorem edgeWeight_bounds(S:ℕ)(S0:2≤S)(z:ℤ)(b:Bool):
    0≤edgeWeight S z b∧edgeWeight S z b≤1:=by
  unfold edgeWeight
  by_cases H:valid S z∧valid S (z+dir b)
  · rw [if_pos H]
    cases B:b
    · simp only [Bool.false_eq_true,if_false]
      let j:ℕ:=(z-1).toNat
      have V:valid S z∧valid S (z-1):=by simpa [dir,B,sub_eq_add_neg] using H
      have J:j+1<S:=by unfold j valid at *;omega
      have P:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
      have U:(2:ℝ)≤S:=by exact_mod_cast S0
      have R:supportR S≤(S:ℝ):=by unfold supportR;linarith
      refine ⟨by positivity [(jacBeta_pos j).le],?_⟩
      apply (div_le_iff₀ (sq_pos_of_pos P)).mpr
      have B0:=beta_support S j J
      nlinarith [mul_nonneg (sub_nonneg.mpr R) (show 0≤supportR S+(S:ℝ) by unfold supportR;positivity)]
    · simp
  · simp [H]

theorem pathWeight_bounds(S:ℕ)(S0:2≤S)(r:ℕ)(z:ℤ)(w:Word r):
    0≤pathWeight S r z w∧pathWeight S r z w≤1:=by
  induction r generalizing z with
  | zero=>simp [pathWeight]
  | succ r ih=>
    rw [pathWeight]
    have A:=edgeWeight_bounds S S0 z (w 0)
    have B:=ih (z+dir (w 0)) (Fin.tail w)
    exact ⟨mul_nonneg A.1 B.1,(mul_le_mul A.2 B.2 B.1 zero_le_one).trans_eq (mul_one _)⟩

theorem edge_approx(S i R:ℕ)(S0:2≤S)(I:i<S)(z:ℤ)(b:Bool)
    (V:valid S z)(W:valid S (z+dir b))
    (L:(i:ℤ)-(R:ℤ)≤z)(U:z≤(i:ℤ)+(R:ℤ)):
    |edgeWeight S z b-refEdge S i b|≤((R:ℝ)+1)/(S:ℝ):=by
  have Sr:0<(S:ℝ):=by exact_mod_cast (show 0<S by omega)
  have S1:1≤(S:ℝ):=by exact_mod_cast (show 1≤S by omega)
  unfold edgeWeight refEdge
  rw [if_pos ⟨V,W⟩]
  cases B:b
  · simp only [Bool.false_eq_true,if_false]
    let j:ℕ:=(z-1).toNat
    have Z1:0≤z-1:=by
      have W':valid S (z-1):=by simpa [dir,B,sub_eq_add_neg] using W
      exact W'.1
    have J:((j:ℝ)+1)=(z:ℝ):=by
      have H:((j:ℤ)+1)=z:=by unfold j;omega
      exact_mod_cast H
    have A:=beta_error_bound j
    unfold leadingBeta at A
    rw [J] at A
    have E:|jacBeta j-(z:ℝ)^2/16|≤1:=by rw [abs_of_nonneg A.1];exact A.2
    have Lr:(i:ℝ)-(R:ℝ)≤(z:ℝ):=by exact_mod_cast L
    have Ur:(z:ℝ)≤(i:ℝ)+(R:ℝ):=by exact_mod_cast U
    have Zr:0≤(z:ℝ):=by exact_mod_cast V.1
    have Zs:(z:ℝ)≤(S:ℝ):=by exact_mod_cast V.2.le
    have Is:(i:ℝ)≤(S:ℝ):=by exact_mod_cast I.le
    have A1:|(z:ℝ)-(i:ℝ)|≤(R:ℝ):=abs_le.mpr ⟨by linarith,by linarith⟩
    have A2:|(z:ℝ)+(i:ℝ)|≤2*(S:ℝ):=by
      rw [abs_of_nonneg (by positivity)];linarith
    have F:|(z:ℝ)^2-(i:ℝ)^2|≤2*(S:ℝ)*(R:ℝ):=by
      rw [show (z:ℝ)^2-(i:ℝ)^2=((z:ℝ)-(i:ℝ))*((z:ℝ)+(i:ℝ)) by ring,abs_mul]
      exact (mul_le_mul A1 A2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have G:|(z:ℝ)^2/16-(i:ℝ)^2/16|≤(2*(S:ℝ)*(R:ℝ))/16:=by
      rw [←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<16)]
      exact div_le_div_of_nonneg_right F (by norm_num)
    have H:|jacBeta j-(i:ℝ)^2/16|≤1+(2*(S:ℝ)*(R:ℝ))/16:=by
      calc
        _=|(jacBeta j-(z:ℝ)^2/16)+((z:ℝ)^2/16-(i:ℝ)^2/16)|:=by congr 1;ring
        _≤_ := (abs_add_le _ _).trans (add_le_add E G)
    unfold gridWeight
    change |jacBeta j/(S:ℝ)^2-(i:ℝ)^2/(16*(S:ℝ)^2)|≤_
    rw [show jacBeta j/(S:ℝ)^2-(i:ℝ)^2/(16*(S:ℝ)^2)=
      (jacBeta j-(i:ℝ)^2/16)/(S:ℝ)^2 by ring,
      abs_div,abs_of_nonneg (sq_nonneg (S:ℝ))]
    apply (div_le_iff₀ (sq_pos_of_pos Sr)).mpr
    apply H.trans
    field_simp [Sr.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr S1) (show 0≤(R:ℝ) by positivity)]
  · simp [B]
    positivity

private theorem product_error(a b c d δ η:ℝ)
    (B:|b|≤1)(C:|c|≤1)(A:|a-c|≤δ)(D:|b-d|≤η):
    |a*b-c*d|≤δ+η:=by
  calc
    _=|(a-c)*b+c*(b-d)|:=by congr 1;ring
    _≤|a-c| * |b| + |c| * |b-d|:=by
      simpa [abs_mul] using abs_add_le ((a-c)*b) (c*(b-d))
    _≤δ*1+1*η:=add_le_add (mul_le_mul A B (abs_nonneg _) ((abs_nonneg _).trans A))
      (mul_le_mul C D (abs_nonneg _) zero_le_one)
    _=_:=by ring

/-- Interior margin R ensures a walk with at most R steps stays in
the actual finite matrix. Track remaining distance to the origin
through the induction, rather than taking a limit with moving j. -/
theorem bulk_walk_error(S i R r:ℕ)(S0:2≤S)(IL:R ≤ i)(IR:i+R<S)
    (K:r≤R)(z:ℤ)(L:(i:ℤ)-((R-r:ℕ):ℤ)≤z)(U:z≤(i:ℤ)+((R-r:ℕ):ℤ))
    (w:Word r):
    |pathWeight S r z w-(gridWeight S i)^(downs r w)|≤(r:ℝ)*((R:ℝ)+1)/(S:ℝ):=by
  induction r generalizing z with
  | zero=>simp [pathWeight,downs]
  | succ r ih=>
    have T:dir (w 0)=1∨dir (w 0)= -1:=by cases H:w 0 <;> simp [dir]
    have L':(i:ℤ)-((R-r:ℕ):ℤ)≤z+dir (w 0):=by omega
    have U':z+dir (w 0)≤(i:ℤ)+((R-r:ℕ):ℤ):=by omega
    have Z:valid S z:=by unfold valid;omega
    have Z':valid S (z+dir (w 0)):=by unfold valid;omega
    have E:=edge_approx S i R S0 (by omega) z (w 0) Z Z' (by omega) (by omega)
    have G:=ih (by omega) (z+dir (w 0)) L' U' (Fin.tail w)
    rw [pathWeight,downs]
    have F:(gridWeight S i)^((if w 0 then 0 else 1)+downs r (Fin.tail w))=
      refEdge S i (w 0)*(gridWeight S i)^(downs r (Fin.tail w)):=by
      cases H:w 0 <;>simp [refEdge,H,pow_add]
    rw [F]
    have B:=pathWeight_bounds S S0 r (z+dir (w 0)) (Fin.tail w)
    have C:=gridWeight_bounds S i S0 (by omega)
    have D:|refEdge S i (w 0)|≤1:=by
      cases H:w 0 <;>simp [refEdge,H,abs_of_nonneg C.1,C.2]
    have P:=product_error (edgeWeight S z (w 0))
      (pathWeight S r (z+dir (w 0)) (Fin.tail w))
      (refEdge S i (w 0)) ((gridWeight S i)^(downs r (Fin.tail w)))
      (((R:ℝ)+1)/(S:ℝ)) ((r:ℝ)*((R:ℝ)+1)/(S:ℝ))
      (by rw [abs_of_nonneg B.1];exact B.2) D E G
    apply P.trans
    push_cast
    ring_nf
    exact le_rfl

theorem complete_bulk_weights(S i r:ℕ)(S0:2≤S)(IL:r ≤ i)(IR:i+r<S)(w:Word r):
    |pathWeight S r (i:ℤ) w-(gridWeight S i)^(downs r w)|≤(r:ℝ)*((r:ℝ)+1)/(S:ℝ):=
  bulk_walk_error S i r r S0 IL IR le_rfl _ (by simp) (by simp) w

#print axioms complete_bulk_weights
end AdS5CFT4.Perturbative.QSC.Hahn
