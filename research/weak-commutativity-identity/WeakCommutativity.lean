import Mathlib

namespace WeakCommutativity

variable {A G : Type*} [CommGroup A] [Group G]

def cross (u v : G) : G := u⁻¹ * v⁻¹ * u * v

def conjugate (u v : G) : G := v⁻¹ * u * v

private theorem product_commuting_relation {u v U V : G}
    (left : Commute u U) (right : Commute v V)
    (products : Commute (u * v) (U * V)) :
    U⁻¹ * v * U * v⁻¹ = u⁻¹ * V * u * V⁻¹ := by
  have conj := congrArg (fun w => u⁻¹ * U⁻¹ * w * v⁻¹ * V⁻¹) products.eq
  calc
    _ = u⁻¹ * U⁻¹ * ((u * v) * (U * V)) * v⁻¹ * V⁻¹ := by
      rw [left.inv_inv.eq]
      calc
        _ = U⁻¹ * v * U * (v⁻¹ * V) * V⁻¹ := by group
        _ = U⁻¹ * v * U * (V * v⁻¹) * V⁻¹ := by rw [right.symm.inv_right.eq]
        _ = _ := by group
    _ = u⁻¹ * U⁻¹ * ((U * V) * (u * v)) * v⁻¹ * V⁻¹ := conj
    _ = _ := by group

theorem cross_swap (a b : A →* G) (pointwise : ∀ x, Commute (a x) (b x)) (x y : A) :
    cross (a x) (b y) = cross (b x) (a y) := by
  have relation := product_commuting_relation (pointwise x) (pointwise y⁻¹) (by
    simpa only [map_mul] using pointwise (x * y⁻¹))
  simpa [cross] using relation.symm

private theorem cross_mul_left (u v t : G) :
    cross (u * v) t = conjugate (cross u t) v * cross v t := by
  unfold cross conjugate
  group

theorem conjugation_agrees_on_cross (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x)) (x y z : A) :
    conjugate (cross (a x) (b y)) (a z) = conjugate (cross (a x) (b y)) (b z) := by
  have swapped := cross_swap a b pointwise (x * z) y
  rw [map_mul, map_mul, cross_mul_left, cross_mul_left, ← cross_swap a b pointwise z y,
    ← cross_swap a b pointwise x y] at swapped
  exact mul_right_cancel swapped

private theorem conjugate_comp (g u v : G) :
    conjugate (conjugate g u) v = conjugate g (u * v) := by
  unfold conjugate
  group

private theorem conjugate_mul (g h u : G) :
    conjugate (g * h) u = conjugate g u * conjugate h u := by
  unfold conjugate
  group

private theorem conjugate_inv (g u : G) :
    conjugate g⁻¹ u = (conjugate g u)⁻¹ := by
  unfold conjugate
  group

private theorem conjugate_cross_eq_product (a b : A →* G) (x y u : A) :
    conjugate (cross (a x) (b y)) (a u) =
      cross (a (x * u)) (b y) * (cross (a u) (b y))⁻¹ := by
  rw [map_mul, cross_mul_left]
  group

private theorem second_conjugation_agrees (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x)) (x y u v : A) :
    conjugate (conjugate (cross (a x) (b y)) (a u)) (b v) =
      conjugate (conjugate (cross (a x) (b y)) (a u)) (a v) := by
  rw [conjugate_cross_eq_product a b x y u]
  simp only [conjugate_mul, conjugate_inv, conjugation_agrees_on_cross a b pointwise]

theorem cross_commutes_with_cross (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x)) (x y u v : A) :
    Commute (cross (a x) (b y)) (cross (a u) (b v)) := by
  let h := cross (a x) (b y)
  have under (s t : A) :
      conjugate (conjugate h (a s)) (b t) =
        conjugate (conjugate h (a s)) (a t) := second_conjugation_agrees a b pointwise x y s t
  have cancel : u⁻¹ * v⁻¹ * u = v⁻¹ := by
    rw [mul_comm u⁻¹ v⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have fixed : conjugate h (cross (a u) (b v)) = h := by
    calc
      _ = conjugate (conjugate (conjugate (conjugate h (a u⁻¹)) (b v⁻¹)) (a u)) (b v) := by
        simp only [cross, map_inv, conjugate_comp]
      _ = conjugate (conjugate h (a v⁻¹)) (b v) := by
        rw [under u⁻¹ v⁻¹]
        simp only [conjugate_comp, ← map_mul, cancel]
      _ = h := by
        rw [under v⁻¹ v, conjugate_comp, ← map_mul, inv_mul_cancel, map_one]
        simp [conjugate]
  change Commute h (cross (a u) (b v))
  unfold Commute SemiconjBy
  calc
    h * cross (a u) (b v) = cross (a u) (b v) * conjugate h (cross (a u) (b v)) := by
      unfold conjugate
      group
    _ = _ := by rw [fixed]

private def displacement (h g : G) : G := conjugate h g * h⁻¹

private theorem displacement_symm (a b : A →* G) (pointwise : ∀ x, Commute (a x) (b x))
    (x y z : A) :
    displacement (cross (a x) (b y)) (a z) = displacement (cross (a z) (b y)) (a x) := by
  let h := cross (a x) (b y)
  let k := cross (a z) (b y)
  have identity : conjugate h (a z) * k = conjugate k (a x) * h := by
    have same := congrArg (fun w => cross (a w) (b y)) (mul_comm x z)
    simpa only [map_mul, cross_mul_left, h, k] using same
  have cancel : h * (k⁻¹ * h⁻¹) = k⁻¹ := by
    rw [← mul_assoc, (cross_commutes_with_cross a b pointwise x y z y).inv_right.eq, mul_assoc,
      mul_inv_cancel, mul_one]
  unfold displacement
  change conjugate h (a z) * h⁻¹ = conjugate k (a x) * k⁻¹
  calc
    _ = (conjugate h (a z) * k) * (k⁻¹ * h⁻¹) := by group
    _ = (conjugate k (a x) * h) * (k⁻¹ * h⁻¹) := by rw [identity]
    _ = _ := by rw [mul_assoc, cancel]

private theorem displacement_swap (a b : A →* G) (pointwise : ∀ x, Commute (a x) (b x))
    (x y z : A) :
    displacement (cross (a y) (b x)) (a z) = (displacement (cross (a x) (b y)) (a z))⁻¹ := by
  let h := cross (a x) (b y)
  have swapped : cross (a y) (b x) = h⁻¹ := by
    rw [cross_swap a b pointwise y x]
    unfold h cross
    group
  have commute : Commute h (conjugate h (a z)) := by
    dsimp [h]
    rw [conjugate_cross_eq_product a b x y z]
    exact (cross_commutes_with_cross a b pointwise x y (x * z) y).mul_right
      (cross_commutes_with_cross a b pointwise x y z y).inv_right
  rw [swapped]
  change conjugate h⁻¹ (a z) * (h⁻¹)⁻¹ = (conjugate h (a z) * h⁻¹)⁻¹
  rw [conjugate_inv, inv_inv, commute.inv_right.symm.eq]
  group

theorem cross_commutes_with_images (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x))
    (no_involutions : ∀ g : G, g ^ 2 = 1 → g = 1) (x y z : A) :
    Commute (cross (a x) (b y)) (a z) ∧ Commute (cross (a x) (b y)) (b z) := by
  let D (r s t : A) := displacement (cross (a r) (b s)) (a t)
  have symm (r s t : A) : D r s t = D t s r := displacement_symm a b pointwise r s t
  have swap (r s t : A) : D r s t = (D s r t)⁻¹ := displacement_swap a b pointwise s r t
  have involutive : D x y z = (D x y z)⁻¹ := by
    calc
      _ = D z y x := symm x y z
      _ = (D y z x)⁻¹ := swap z y x
      _ = (D x z y)⁻¹ := congrArg Inv.inv (symm y z x)
      _ = D z x y := by rw [swap x z y, inv_inv]
      _ = D y x z := symm z x y
      _ = _ := swap y x z
  have trivial : D x y z = 1 := by
    apply no_involutions
    rw [pow_two, ← inv_eq_iff_mul_eq_one]
    exact involutive.symm
  let h := cross (a x) (b y)
  have fixedA : conjugate h (a z) = h := by
    calc
      _ = D x y z * h := by
        change _ = (conjugate h (a z) * h⁻¹) * h
        group
      _ = _ := by rw [trivial, one_mul]
  have fixedB : conjugate h (b z) = h :=
    (conjugation_agrees_on_cross a b pointwise x y z).symm.trans fixedA
  have ofFixed {g : G} (fixed : conjugate h g = h) : Commute h g := by
    unfold Commute SemiconjBy
    calc
      h * g = g * conjugate h g := by unfold conjugate; group
      _ = _ := by rw [fixed]
  exact ⟨ofFixed fixedA, ofFixed fixedB⟩


theorem cross_mul_first (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x))
    (noInvolutions : ∀ g : G, g ^ 2 = 1 → g = 1) (x y z : A) :
    cross (a (x * y)) (b z) = cross (a x) (b z) * cross (a y) (b z) := by
  have commute := (cross_commutes_with_images a b pointwise noInvolutions x z y).1
  have fixed : conjugate (cross (a x) (b z)) (a y) = cross (a x) (b z) := by
    rw [conjugate, mul_assoc, commute.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [map_mul, cross_mul_left, fixed]

theorem cross_mul_second (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x))
    (noInvolutions : ∀ g : G, g ^ 2 = 1 → g = 1) (x y z : A) :
    cross (a x) (b (y * z)) = cross (a x) (b y) * cross (a x) (b z) := by
  have expansion (u v w : G) : cross u (v * w) =
      cross u w * conjugate (cross u v) w := by
    unfold cross conjugate
    group
  have commute := (cross_commutes_with_images a b pointwise noInvolutions x y z).2
  rw [map_mul, expansion, conjugate, mul_assoc (b z)⁻¹, commute.eq,
    ← mul_assoc (b z)⁻¹, inv_mul_cancel, one_mul]
  exact (cross_commutes_with_cross a b pointwise x z x y).eq

theorem crosses_generated_by_generator_pairs (a b : A →* G)
    (pointwise : ∀ x, Commute (a x) (b x))
    (noInvolutions : ∀ g : G, g ^ 2 = 1 → g = 1) {S : Set A}
    (generates : Subgroup.closure S = ⊤) :
    Subgroup.closure {g : G | ∃ x y : A, cross (a x) (b y) = g} =
      Subgroup.closure {g : G | ∃ x ∈ S, ∃ y ∈ S, cross (a x) (b y) = g} := by
  let H := Subgroup.closure {g : G | ∃ x ∈ S, ∃ y ∈ S, cross (a x) (b y) = g}
  let first (y : A) : A →* G :=
    ⟨⟨fun x => cross (a x) (b y), by simp [cross]⟩,
      fun x z => cross_mul_first a b pointwise noInvolutions x z y⟩
  let second (x : A) : A →* G :=
    ⟨⟨fun y => cross (a x) (b y), by simp [cross]⟩,
      fun y z => cross_mul_second a b pointwise noInvolutions x y z⟩
  have all_mem (f : A →* G) (onGenerators : ∀ x ∈ S, f x ∈ H) (x : A) : f x ∈ H := by
    have contained : Subgroup.closure S ≤ H.comap f :=
      (Subgroup.closure_le _).mpr onGenerators
    exact contained (by rw [generates]; exact Subgroup.mem_top x)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, y, rfl⟩
    apply all_mem (first y) _ x
    intro s hs
    apply all_mem (second s) _ y
    intro t ht
    exact Subgroup.subset_closure ⟨s, hs, t, ht, rfl⟩
  · apply Subgroup.closure_mono
    rintro _ ⟨x, _, y, _, rfl⟩
    exact ⟨x, y, rfl⟩

end WeakCommutativity

#print axioms WeakCommutativity.cross_swap
#print axioms WeakCommutativity.conjugation_agrees_on_cross

#print axioms WeakCommutativity.cross_commutes_with_cross

#print axioms WeakCommutativity.cross_commutes_with_images

#print axioms WeakCommutativity.cross_mul_first
#print axioms WeakCommutativity.cross_mul_second
#print axioms WeakCommutativity.crosses_generated_by_generator_pairs
