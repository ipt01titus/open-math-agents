// Optional full-board rule cross-check. Record the *entire* set of legal
// opposing moves even for branches which stop their search after a failure.
inline void recordOpponent(const Board& p) {
    static bool busy=false;
    if(busy)return;
    busy=true;
    static ofstream out(getenv("CHESS_LOG"), ios::binary);
    assert(out.good());
    array<uint64_t,8> board{p.side[0],p.side[1],p.pc[0],p.pc[1],p.pc[2],p.pc[3],p.pc[4],p.pc[5]};
    vector<uint16_t> moves;
    p.each<0>(1,[&](M m){
        if(!p.moved(1,m).checked(1)){
            int promote=(m.t==m.u?0:m.u+1);
            moves.push_back(uint16_t(m.a|(m.b<<6)|(promote<<12)));
        }
        return false;
    });
    assert(moves.size()<256);
    out.write(reinterpret_cast<const char*>(board.data()),64);
    out.put(char(p.ep+1));out.put(char(p.rights));out.put(char(moves.size()));
    out.write(reinterpret_cast<const char*>(moves.data()),2*moves.size());
    assert(out.good());
    busy=false;
}
