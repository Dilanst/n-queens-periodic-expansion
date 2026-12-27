import ReinasTercero.ArmazonHilo

/-! # Armazones, 4: las condiciones se conservan al añadir un hilo -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {p : Raya V × Raya V}
variable {P : List (Raya V × Raya V)} {B : ℤ → ℤ → V → ℤ} {h : Hilo p.1.fam p.2.fam}

/-- Un paso viejo y uno del hilo, lícitos los dos y con los mismos extremos, dan un paso lícito nuevo. -/
theorem ar_paso {x : V → ℤ} {t : Bool ⊕ h.Y → ℤ} (hx : R.licito x) (ht : h.red.licito t)
    (h1 : t (.inl false) = co_val p.1.c x) (h2 : t (.inl true) = co_val p.2.c x) :
    ∃ w, (ar_red R p h).licito w ∧ lleva (ar_vieja h.Y) w = x ∧ lleva (ar_nueva p h.Y) w = t := by
  obtain ⟨e1,e2⟩ := ar_junta (p := p) h1 h2
  exact ⟨_,(ar_redLicito _).mpr ⟨by rwa [e1],by rwa [e2]⟩,e1,e2⟩

/-- Un paso viejo que mueve un número par los extremos oblicuos se prolonga con el interior quieto. -/
theorem ar_pasoQuieto (hb : ar_Buen h) {x : V → ℤ} (hx : R.licito x) (h1 : p.1.par x) (h2 : p.2.par x) :
    ∃ w, (ar_red R p h).licito w ∧ lleva (ar_vieja h.Y) w = x :=
  (ar_paso (t := Sum.elim (fun b => if b then co_val p.2.c x else co_val p.1.c x) fun _ => 0) hx
    (hb.quieto _ (fun _ => rfl) h1 h2) rfl rfl).imp fun _ a => ⟨a.1,a.2.1⟩

/-- Un paso del hilo con los extremos quietos se prolonga con todo lo viejo quieto. -/
theorem ar_pasoDentro {t : Bool ⊕ h.Y → ℤ} (ht : h.Con t 0 0) :
    ∃ w, (ar_red R p h).licito w ∧ lleva (ar_vieja h.Y) w = (fun _ => 0) ∧ lleva (ar_nueva p h.Y) w = t :=
  ar_paso (fun π _ => by simp) ht.1 (by rw [ht.2.1]; simp [co_val]) (by rw [ht.2.2]; simp [co_val])

theorem ar_enRed {C : Cara (V ⊕ h.Y)} : C ∈ (ar_red R p h).caras ↔
    (∃ D ∈ R.caras, D.trae (ar_vieja h.Y) = C) ∨ ∃ D ∈ h.red.caras, D.trae (ar_nueva p h.Y) = C := by
  simp only [ar_red,ar_une,ar_trae,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    List.mem_map]

theorem ar_enMuros {C : Cara (V ⊕ h.Y)} : C ∈ (ar_red R p h).muros ↔
    (∃ D ∈ R.muros, D.trae (ar_vieja h.Y) = C) ∨ ∃ D ∈ h.red.muros, D.trae (ar_nueva p h.Y) = C := by
  simp only [ar_red,ar_une,ar_trae,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    List.mem_map]

theorem ar_enMallas {C : Cara (V ⊕ h.Y)} : C ∈ (ar_red R p h).mallas ↔
    (∃ D ∈ R.mallas, D.trae (ar_vieja h.Y) = C) ∨ ∃ D ∈ h.red.mallas, D.trae (ar_nueva p h.Y) = C := by
  simp only [ar_red,ar_une,ar_trae,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    List.mem_map]

/-- El paso en bloque nuevo. -/
def ar_bloque (B : ℤ → ℤ → V → ℤ) (h : Hilo p.1.fam p.2.fam) (a b : ℤ) : V ⊕ h.Y → ℤ :=
  Sum.elim (B a b) fun y => h.global a b (.inr y)

theorem ar_bloqueLee (hr : ∀ a b, co_val p.1.c (B a b) = sigue p.1.fam a b ∧
    co_val p.2.c (B a b) = sigue p.2.fam a b) (a b : ℤ) :
    lleva (ar_vieja h.Y) (ar_bloque B h a b) = B a b ∧
      lleva (ar_nueva p h.Y) (ar_bloque B h a b) = h.global a b :=
  ar_junta (t := h.global a b) (hr a b).1.symm (hr a b).2.symm

/-- En la región nueva los extremos del hilo son líneas del tablero. -/
theorem ar_dentroHilo (hI : ar_Inv R K g (p::P) B) {n : ℕ} (hn : 0 < n) {w : V ⊕ h.Y → ℤ}
    (hw : (ar_red R p h).dentro n w) : h.redT.dentro n (lleva (ar_nueva p h.Y) w) := by
  obtain ⟨h1,h2⟩ := (ar_redDentro n w).mp hw
  have r := hI.rango n _ hn h1 p List.mem_cons_self
  rw [ar_llevaVieja] at r
  refine (ar_redTDentro h n _).mpr ⟨h2,?_⟩
  rw [ar_llevaNueva]
  exact r

theorem ar_regular (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) : Regular (ar_red R p h) (ar_peso g p h) :=
  (ar_dentro (ar_traeRegular hI.regular (ar_vieja h.Y))
    (fun n w _ hw => (ar_traeDentro _ _ n w).mpr ((ar_redDentro n w).mp hw).1)
    (fun s hs => (ar_traeLicito _ _ s).mpr ((ar_redLicito s).mp hs).1)
    (List.subset_append_left _ _) (List.subset_append_left _ _)).co_mul
  (ar_dentro (ar_traeRegular hb.regular (ar_nueva p h.Y))
    (fun n w hn hw => (ar_traeDentro _ _ n w).mpr (ar_dentroHilo hI hn hw))
    (fun s hs => (ar_traeLicito _ _ s).mpr ((ar_redLicito s).mp hs).2)
    (ar_uneTiene _ (List.mem_singleton_self _)).2.2.1 (ar_uneTiene _ (List.mem_singleton_self _)).2.2.2)

theorem ar_caja (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) (n : ℕ) (w : V ⊕ h.Y → ℤ) (hn : 0 < n)
    (hw : (ar_red R p h).dentro n w) : EnCaja (max K h.radio) n w := by
  have m1 : ((K:ℕ):ℤ)*n ≤ ((max K h.radio : ℕ):ℤ)*n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) (by positivity)
  have m2 : ((h.radio:ℕ):ℤ)*n ≤ ((max K h.radio : ℕ):ℤ)*n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) (by positivity)
  intro v
  rcases v with v | y
  · have := hI.caja n _ hn ((ar_redDentro n w).mp hw).1 v
    rw [ar_llevaVieja] at this
    exact this.trans m1
  · have := hb.caja n _ hn (ar_dentroHilo hI hn hw) (.inr y)
    rw [ar_llevaNueva] at this
    exact this.trans m2

/-- Los muros y las mallas nuevos no son nulos: suben con las casillas. -/
theorem ar_noNulos (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) :
    ∀ U ∈ (ar_red R p h).muros ++ (ar_red R p h).mallas, U.c ≠ 0 := by
  have a (D : Cara V) (hD : D ∈ R.muros ++ R.mallas) : (D.trae (ar_vieja h.Y)).c ≠ 0 := by
    intro e
    refine hI.noNulos D hD (funext fun v => ?_)
    have := congrFun e (.inl v)
    simpa [Cara.trae,ar_vieja,Pi.single_apply] using this
  have b (D : Cara (Bool ⊕ h.Y)) (hD : D ∈ h.red.muros ++ h.red.mallas) :
      (D.trae (ar_nueva p h.Y)).c ≠ 0 := by
    intro e
    obtain ⟨a,b,k⟩ := hb.mueve D hD
    apply k
    have l := ar_valTrae (ar_nueva p h.Y) D.c (ar_bloque B h a b)
    rw [(ar_bloqueLee (hI.rayas p List.mem_cons_self) a b).2] at l
    rw [← l]
    change co_val (D.trae (ar_nueva p h.Y)).c _ = 0
    rw [e]
    simp [co_val]
  intro U hU
  rcases List.mem_append.mp hU with hU | hU
  · rcases ar_enMuros.mp hU with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
    · exact a D (List.mem_append_left _ hD)
    · exact b D (List.mem_append_left _ hD)
  · rcases ar_enMallas.mp hU with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
    · exact a D (List.mem_append_right _ hD)
    · exact b D (List.mem_append_right _ hD)

/-- Los enlaces pendientes, vistos en las etiquetas nuevas. -/
def ar_pend (Y : Type) (P : List (Raya V × Raya V)) : List (Raya (V ⊕ Y) × Raya (V ⊕ Y)) :=
  P.map fun q => (ar_raya Y q.1,ar_raya Y q.2)

/-- Cada cara y cada muro tienen un paso paralelo que mueve un número par todas las rayas pendientes. -/
theorem ar_una (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) :
    ∀ C ∈ (ar_red R p h).caras ++ (ar_red R p h).muros, ∃ s, (ar_red R p h).licito s ∧
      (∀ q ∈ ar_pend h.Y P, (2:ℤ) ∣ co_val q.1.c s ∧ (2:ℤ) ∣ co_val q.2.c s) ∧ C.sube s = 0 := by
  have vieja (D : Cara V) (hD : D ∈ R.caras ++ R.muros) : ∃ s, (ar_red R p h).licito s ∧
      (∀ q ∈ ar_pend h.Y P, (2:ℤ) ∣ co_val q.1.c s ∧ (2:ℤ) ∣ co_val q.2.c s) ∧
        (D.trae (ar_vieja h.Y)).sube s = 0 := by
    obtain ⟨x,h1,h2,h3⟩ := hI.una D hD
    have a := h2 p List.mem_cons_self
    obtain ⟨w,w1,w2⟩ := ar_pasoQuieto hb h1 (fun _ => a.1) fun _ => a.2
    refine ⟨w,w1,fun q hq => ?_,by rw [Cara.traeSube,w2]; exact h3⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rw [ar_rayaVal,ar_rayaVal,w2]
    exact h2 r (List.mem_cons_of_mem _ hr)
  intro C hC
  rcases List.mem_append.mp hC with hC | hC
  · rcases ar_enRed.mp hC with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
    · exact vieja D (List.mem_append_left _ hD)
    · obtain ⟨t,t1,t2⟩ := hb.una D hD 0 0
      obtain ⟨w,w1,w2,w3⟩ := ar_pasoDentro (R := R) t1
      refine ⟨w,w1,fun q hq => ?_,by rw [Cara.traeSube,w3]; exact t2⟩
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hq
      rw [ar_rayaVal,ar_rayaVal,w2]
      simp [co_val]
  · rcases ar_enMuros.mp hC with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩
    · exact vieja D (List.mem_append_right _ hD)
    · obtain ⟨a,ha,b,hb',k⟩ := hb.muro D hD
      obtain ⟨e1,e2⟩ := ar_bloqueLee (h := h) (hI.rayas p List.mem_cons_self) a b
      refine ⟨ar_bloque B h a b,(ar_redLicito _).mpr ⟨?_,?_⟩,fun q hq => ?_,by rw [Cara.traeSube,e2]; exact k⟩
      · rw [e1]; exact hI.licito a ha b hb'
      · rw [e2]; exact ar_globalLicito h ha hb'
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        obtain ⟨r1,r2⟩ := hI.rayas r (List.mem_cons_of_mem _ hr) a b
        rw [ar_rayaVal,ar_rayaVal,e1,r1,r2]
        exact ⟨ar_sigueDos _ ha hb',ar_sigueDos _ ha hb'⟩

/-- Un paso que deja quietas dos caras libres. -/
theorem ar_dos (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) : ∀ C ∈ (ar_red R p h).caras,
    ∀ C' ∈ (ar_red R p h).caras, Libres C C' → ∃ s, (ar_red R p h).licito s ∧
      (∀ q ∈ ar_pend h.Y P, q.1.par s ∧ q.2.par s) ∧ C.sube s = 0 ∧ C'.sube s = 0 := by
  -- las rayas pendientes, si lo viejo se mueve como x
  have ray {x : V → ℤ} {w : V ⊕ h.Y → ℤ} (e : lleva (ar_vieja h.Y) w = x)
      (k : ∀ q ∈ P, q.1.par x ∧ q.2.par x) : ∀ q ∈ ar_pend h.Y P, q.1.par w ∧ q.2.par w := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    unfold Raya.par
    rw [ar_rayaVal,ar_rayaVal,e]
    exact k r hr
  -- una cara vieja y una del hilo
  have mixta (D : Cara V) (hD : D ∈ R.caras) (D' : Cara (Bool ⊕ h.Y)) (hD' : D' ∈ h.red.caras) :
      ∃ s, (ar_red R p h).licito s ∧ (∀ q ∈ ar_pend h.Y P, q.1.par s ∧ q.2.par s) ∧
        (D.trae (ar_vieja h.Y)).sube s = 0 ∧ (D'.trae (ar_nueva p h.Y)).sube s = 0 := by
    obtain ⟨x,h1,h2,h3⟩ := hI.una D (List.mem_append_left _ hD)
    obtain ⟨⟨u,hu⟩,v,hv⟩ := h2 p List.mem_cons_self
    obtain ⟨t,⟨t0,t1,t2⟩,t3⟩ := hb.una D' hD' u v
    obtain ⟨w,w1,w2,w3⟩ := ar_paso h1 t0 (t1.trans hu.symm) (t2.trans hv.symm)
    refine ⟨w,w1,ray w2 fun q hq => ?_,by rw [Cara.traeSube,w2]; exact h3,by rw [Cara.traeSube,w3]; exact t3⟩
    exact ⟨fun _ => (h2 q (List.mem_cons_of_mem _ hq)).1,fun _ => (h2 q (List.mem_cons_of_mem _ hq)).2⟩
  intro C hC C' hC' l
  rcases ar_enRed.mp hC with ⟨D,hD,rfl⟩ | ⟨D,hD,rfl⟩ <;> rcases ar_enRed.mp hC' with ⟨D',hD',rfl⟩ | ⟨D',hD',rfl⟩
  · obtain ⟨x,h1,h2,h3,h4⟩ := hI.dos D hD D' hD' (ar_libresTrae l)
    have a := h2 p List.mem_cons_self
    obtain ⟨w,w1,w2⟩ := ar_pasoQuieto hb h1 a.1 a.2
    exact ⟨w,w1,ray w2 fun q hq => h2 q (List.mem_cons_of_mem _ hq),by rw [Cara.traeSube,w2]; exact h3,
      by rw [Cara.traeSube,w2]; exact h4⟩
  · exact mixta D hD D' hD'
  · obtain ⟨s,s1,s2,s3,s4⟩ := mixta D' hD' D hD
    exact ⟨s,s1,s2,s4,s3⟩
  · rcases hb.dos D hD D' hD' (ar_libresTrae l) with ⟨a,ha,b,hb',k1,k2⟩ | ⟨t,t1,t2,t3⟩ |
      ⟨⟨u,v,t,⟨t0,t1,t2⟩,t3,t4⟩,k⟩
    · obtain ⟨e1,e2⟩ := ar_bloqueLee (h := h) (hI.rayas p List.mem_cons_self) a b
      refine ⟨ar_bloque B h a b,(ar_redLicito _).mpr ⟨?_,?_⟩,ray e1 fun q hq => ?_,
        by rw [Cara.traeSube,e2]; exact k1,by rw [Cara.traeSube,e2]; exact k2⟩
      · rw [e1]; exact hI.licito a ha b hb'
      · rw [e2]; exact ar_globalLicito h ha hb'
      · obtain ⟨r1,r2⟩ := hI.rayas q (List.mem_cons_of_mem _ hq) a b
        unfold Raya.par
        rw [r1,r2]
        exact ⟨fun _ => ar_sigueDos _ ha hb',fun _ => ar_sigueDos _ ha hb'⟩
    · obtain ⟨w,w1,w2,w3⟩ := ar_pasoDentro (R := R) t1
      exact ⟨w,w1,ray w2 fun q _ => ⟨fun _ => by simp [co_val],fun _ => by simp [co_val]⟩,
        by rw [Cara.traeSube,w3]; exact t2,by rw [Cara.traeSube,w3]; exact t3⟩
    · rcases hI.extremos p List.mem_cons_self with e | e
      · refine absurd l (k (congrArg Raya.fam e) (ar_nueva p h.Y) ?_)
        simp only [ar_nueva,e,ite_self]
      · obtain ⟨x,x1,x2,x3,x4⟩ := e u v
        obtain ⟨w,w1,w2,w3⟩ := ar_paso x1 t0 (t1.trans x3.symm) (t2.trans x4.symm)
        exact ⟨w,w1,ray w2 fun q hq => x2 q (List.mem_cons_of_mem _ hq),by rw [Cara.traeSube,w3]; exact t3,
          by rw [Cara.traeSube,w3]; exact t4⟩

/-- Las condiciones se conservan al añadir un hilo. -/
theorem ar_anade (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) :
    ar_Inv (ar_red R p h) (max K h.radio) (ar_peso g p h) (ar_pend h.Y P) (ar_bloque B h) where
  caja := ar_caja hI hb
  regular := ar_regular hI hb
  noNulos := ar_noNulos hI hb
  rango := fun n w hn hw q hq => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rw [ar_rayaVal,ar_rayaVal]
    exact hI.rango n _ hn ((ar_redDentro n w).mp hw).1 r (List.mem_cons_of_mem _ hr)
  rayas := fun q hq a b => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rw [ar_rayaVal,ar_rayaVal,(ar_bloqueLee (hI.rayas p List.mem_cons_self) a b).1]
    exact hI.rayas r (List.mem_cons_of_mem _ hr) a b
  licito := fun a ha b hb' => by
    obtain ⟨e1,e2⟩ := ar_bloqueLee (h := h) (hI.rayas p List.mem_cons_self) a b
    refine (ar_redLicito _).mpr ⟨?_,?_⟩
    · rw [e1]; exact hI.licito a ha b hb'
    · rw [e2]; exact ar_globalLicito h ha hb'
  una := ar_una hI hb
  dos := ar_dos hI hb
  extremos := fun q hq => by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rcases hI.extremos r (List.mem_cons_of_mem _ hr) with e | e
    · exact Or.inl (congrArg (ar_raya h.Y) e)
    · refine Or.inr fun u v => ?_
      obtain ⟨x,x1,x2,x3,x4⟩ := e u v
      have a := x2 p List.mem_cons_self
      obtain ⟨w,w1,w2⟩ := ar_pasoQuieto hb x1 a.1 a.2
      refine ⟨w,w1,fun q' hq' => ?_,by rw [ar_rayaVal,w2]; exact x3,by rw [ar_rayaVal,w2]; exact x4⟩
      obtain ⟨r',hr',rfl⟩ := List.mem_map.mp hq'
      unfold Raya.par
      rw [ar_rayaVal,ar_rayaVal,w2]
      exact x2 r' (List.mem_cons_of_mem _ hr')

end
end ReinasTercero
